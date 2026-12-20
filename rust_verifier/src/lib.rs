#![forbid(unsafe_code)]

//! Zero-dependency Rust reference implementation and verifier for hybrid-radix
//! `WOTS+C`, stateful `XMSS-WOTS+C`, and Bitcoin BIP-360 Pay-to-Merkle-Root (`P2MR`, `bc1z`).
//!
//! - Zero external crates (`[dependencies]` empty)
//! - Zero `unsafe` code (`#![forbid(unsafe_code)]`)
//! - Exact FIPS 180-4 `SHA-256`, BIP-340 tagged hashes (`TapLeaf`, `TapBranch`, `TapSighash`)
//! - Canonical 1/3/5/9-byte Bitcoin `CompactSize` encoder/decoder (rejecting non-minimal encodings)
//! - BIP-350 / BIP-360 Bech32m (`bc1z`, witness v2) encoder/decoder
//! - Counter-mode `SHA-256` XOF exact-domain `WOTS+C` signer/verifier (`196 B`, `211 B`, `243 B`)
//! - Stateful `XMSS-WOTS+C` (`q = 256`, `h = 8`, `325 B`) signer/verifier
//! - Full BIP-360 P2MR script-tree witness validation and BIP-141 weight / vbytes accounting

use std::collections::BTreeMap;
use std::fmt;

/// Draft Tapscript opcode slot (`OP_SUCCESS188` = `0xbc`) for `OP_CHECKSIG_WOTSC`.
pub const OP_CHECKSIG_WOTSC: u8 = 0xbc;
/// Standard BIP-342 / BIP-360 Tapscript leaf version (`0xc0`).
pub const TAPSCRIPT_LEAF_VERSION: u8 = 0xc0;

/// Official BIP-360 v0.13.0 P2MR Tapscript control byte (`0xc0 | 0x01 = 0xc1`;
/// BIP-360 mandates `(control_block[0] & 0x01) == 1` and `leaf_version = control_block[0] & 0xfe`).
pub const P2MR_TAPSCRIPT_CONTROL_BYTE: u8 = TAPSCRIPT_LEAF_VERSION | 0x01;
/// BIP-350 Bech32m checksum constant.
const BECH32M_CONST: u32 = 0x2bc8_30a3;
const BECH32_CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";

/// Error type returned by all decoders and verifiers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyError {
    InvalidHex(String),
    CompactSizeTruncated,
    CompactSizeNonMinimal,
    Bech32mInvalid(String),
    InvalidScriptPubKey,
    InvalidControlBlock,
    InvalidWitnessStack,
    InvalidLeafScript,
    InvalidSignatureLength { expected: usize, got: usize },
    InvalidSighashType(u8),
    XofDecodeRejected,
    MerkleCommitmentMismatch,
    PublicKeyMismatch,
    XmssLeafOutOfRange,
    SigningBudgetExhausted,
    JsonError(String),
    VectorMismatch(String),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerifyError::InvalidHex(m) => write!(f, "invalid hex: {m}"),
            VerifyError::CompactSizeTruncated => write!(f, "CompactSize truncated"),
            VerifyError::CompactSizeNonMinimal => write!(f, "CompactSize non-minimal encoding"),
            VerifyError::Bech32mInvalid(m) => write!(f, "Bech32m invalid: {m}"),
            VerifyError::InvalidScriptPubKey => write!(f, "invalid BIP-360 P2MR scriptPubKey"),
            VerifyError::InvalidControlBlock => write!(f, "invalid BIP-360 P2MR control block"),
            VerifyError::InvalidWitnessStack => write!(f, "invalid P2MR witness stack"),
            VerifyError::InvalidLeafScript => write!(f, "invalid P2MR WOTS+C leaf script"),
            VerifyError::InvalidSignatureLength { expected, got } => {
                write!(f, "invalid signature length: expected {expected}, got {got}")
            }
            VerifyError::InvalidSighashType(t) => write!(f, "invalid sighash type: 0x{t:02x}"),
            VerifyError::XofDecodeRejected => {
                write!(f, "WOTS+C counter-mode XOF digest rejected (prefix/domain/sum)")
            }
            VerifyError::MerkleCommitmentMismatch => {
                write!(f, "BIP-360 P2MR Merkle root commitment mismatch")
            }
            VerifyError::PublicKeyMismatch => write!(f, "WOTS+C / XMSS public key root mismatch"),
            VerifyError::XmssLeafOutOfRange => write!(f, "XMSS leaf index out of range"),
            VerifyError::SigningBudgetExhausted => write!(f, "WOTS+C counter search exhausted"),
            VerifyError::JsonError(m) => write!(f, "JSON parse error: {m}"),
            VerifyError::VectorMismatch(m) => write!(f, "vector verification failed: {m}"),
        }
    }
}

impl std::error::Error for VerifyError {}

// ============================================================================
// 1. Hex Utilities
// ============================================================================

pub fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn hex_decode(s: &str) -> Result<Vec<u8>, VerifyError> {
    if s.len() % 2 != 0 {
        return Err(VerifyError::InvalidHex("odd hex length".to_string()));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for i in (0..bytes.len()).step_by(2) {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, VerifyError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(VerifyError::InvalidHex(format!("bad hex byte 0x{b:02x}"))),
    }
}

pub fn hex_decode_32(s: &str) -> Result<[u8; 32], VerifyError> {
    let v = hex_decode(s)?;
    if v.len() != 32 {
        return Err(VerifyError::InvalidHex(format!(
            "expected 32 bytes, got {}",
            v.len()
        )));
    }
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&v);
    Ok(arr)
}

// ============================================================================
// 2. FIPS 180-4 SHA-256 & BIP-340 Tagged Hashes
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bits: u64,
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: SHA256_IV,
            buf: [0u8; 64],
            buf_len: 0,
            total_bits: 0,
        }
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_bits = self.total_bits.wrapping_add((data.len() as u64) * 8);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                Self::compress(&mut self.state, &block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            Self::compress(&mut self.state, &block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bits;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            Self::compress(&mut self.state, &block);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        Self::compress(&mut self.state, &block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
}

pub fn tagged_hash(tag: &str, msg: &[u8]) -> [u8; 32] {
    let th = sha256(tag.as_bytes());
    let mut h = Sha256::new();
    h.update(&th);
    h.update(&th);
    h.update(msg);
    h.finalize()
}

/// Official BIP-341 / BIP-360 `TapLeaf` tagged hash.
pub fn tap_leaf_hash(leaf_version: u8, script: &[u8]) -> [u8; 32] {
    let th = sha256(b"TapLeaf");
    let cs = encode_compact_size(script.len() as u64);
    let mut h = Sha256::new();
    h.update(&th);
    h.update(&th);
    h.update(&[leaf_version]);
    h.update(&cs);
    h.update(script);
    h.finalize()
}

/// Official BIP-341 / BIP-360 `TapBranch` tagged hash with lexicographic child sorting.
pub fn tap_branch_hash(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let th = sha256(b"TapBranch");
    let mut h = Sha256::new();
    h.update(&th);
    h.update(&th);
    if a <= b {
        h.update(a);
        h.update(b);
    } else {
        h.update(b);
        h.update(a);
    }
    h.finalize()
}

/// Official BIP-341 / BIP-360 `TapSighash` tagged hash.
pub fn tap_sighash(msg: &[u8]) -> [u8; 32] {
    tagged_hash("TapSighash", msg)
}

// ============================================================================
// 3. Bitcoin Canonical CompactSize (1/3/5/9 bytes)
// ============================================================================

pub fn compact_size_len(n: u64) -> usize {
    if n < 253 {
        1
    } else if n <= 0xffff {
        3
    } else if n <= 0xffff_ffff {
        5
    } else {
        9
    }
}

pub fn encode_compact_size(n: u64) -> Vec<u8> {
    if n < 253 {
        vec![n as u8]
    } else if n <= 0xffff {
        let b = (n as u16).to_le_bytes();
        vec![0xfd, b[0], b[1]]
    } else if n <= 0xffff_ffff {
        let b = (n as u32).to_le_bytes();
        vec![0xfe, b[0], b[1], b[2], b[3]]
    } else {
        let b = n.to_le_bytes();
        let mut out = Vec::with_capacity(9);
        out.push(0xff);
        out.extend_from_slice(&b);
        out
    }
}

/// Decodes a canonical Bitcoin `CompactSize`, returning `(value, bytes_consumed)`.
/// Strictly rejects truncated buffers and non-minimal encodings.
pub fn decode_compact_size(bytes: &[u8]) -> Result<(u64, usize), VerifyError> {
    if bytes.is_empty() {
        return Err(VerifyError::CompactSizeTruncated);
    }
    match bytes[0] {
        0..=252 => Ok((bytes[0] as u64, 1)),
        0xfd => {
            if bytes.len() < 3 {
                return Err(VerifyError::CompactSizeTruncated);
            }
            let v = u16::from_le_bytes([bytes[1], bytes[2]]) as u64;
            if v < 253 {
                return Err(VerifyError::CompactSizeNonMinimal);
            }
            Ok((v, 3))
        }
        0xfe => {
            if bytes.len() < 5 {
                return Err(VerifyError::CompactSizeTruncated);
            }
            let v = u32::from_le_bytes([bytes[1], bytes[2], bytes[3], bytes[4]]) as u64;
            if v <= 0xffff {
                return Err(VerifyError::CompactSizeNonMinimal);
            }
            Ok((v, 5))
        }
        0xff => {
            if bytes.len() < 9 {
                return Err(VerifyError::CompactSizeTruncated);
            }
            let v = u64::from_le_bytes([
                bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8],
            ]);
            if v <= 0xffff_ffff {
                return Err(VerifyError::CompactSizeNonMinimal);
            }
            Ok((v, 9))
        }
    }
}

// ============================================================================
// 4. BIP-350 / BIP-360 Bech32m (`bc1z`, Witness Version 2)
// ============================================================================

fn bech32_polymod(values: &[u8]) -> u32 {
    const GEN: [u32; 5] = [
        0x3b6a_57b2,
        0x2650_8e6d,
        0x1ea1_19fa,
        0x3d42_33dd,
        0x2a14_62b3,
    ];
    let mut chk: u32 = 1;
    for &v in values {
        let top = chk >> 25;
        chk = ((chk & 0x01ff_ffff) << 5) ^ (v as u32);
        for (i, &g) in GEN.iter().enumerate() {
            if ((top >> i) & 1) != 0 {
                chk ^= g;
            }
        }
    }
    chk
}

fn bech32_hrp_expand(hrp: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(hrp.len() * 2 + 1);
    for b in hrp.bytes() {
        out.push(b >> 5);
    }
    out.push(0);
    for b in hrp.bytes() {
        out.push(b & 31);
    }
    out
}

fn convert_bits(data: &[u8], from_bits: u32, to_bits: u32, pad: bool) -> Result<Vec<u8>, VerifyError> {
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    let maxv: u32 = (1 << to_bits) - 1;
    let mut ret = Vec::new();
    for &value in data {
        let v = value as u32;
        if (v >> from_bits) != 0 {
            return Err(VerifyError::Bech32mInvalid("value exceeds bit width".into()));
        }
        acc = (acc << from_bits) | v;
        bits += from_bits;
        while bits >= to_bits {
            bits -= to_bits;
            ret.push(((acc >> bits) & maxv) as u8);
        }
    }
    if pad {
        if bits > 0 {
            ret.push(((acc << (to_bits - bits)) & maxv) as u8);
        }
    } else if bits >= from_bits || ((acc << (to_bits - bits)) & maxv) != 0 {
        return Err(VerifyError::Bech32mInvalid("invalid non-zero padding".into()));
    }
    Ok(ret)
}

/// Encodes a SegWit v1..=16 Bech32m address (e.g. `hrp = "bc"`, `witver = 2` -> `bc1z...`).
pub fn encode_bech32m(hrp: &str, witver: u8, witprog: &[u8]) -> Result<String, VerifyError> {
    if hrp.is_empty() || hrp.len() > 83 || !hrp.bytes().all(|b| (33..=126).contains(&b)) {
        return Err(VerifyError::Bech32mInvalid("invalid HRP".into()));
    }
    if !(1..=16).contains(&witver) {
        return Err(VerifyError::Bech32mInvalid(
            "Bech32m requires witness version 1..=16".into(),
        ));
    }
    if !(2..=40).contains(&witprog.len()) {
        return Err(VerifyError::Bech32mInvalid(
            "witness program length must be 2..=40 bytes".into(),
        ));
    }
    let hrp_lower = hrp.to_ascii_lowercase();
    let mut data = Vec::with_capacity(1 + (witprog.len() * 8 + 4) / 5 + 6);
    data.push(witver);
    data.extend_from_slice(&convert_bits(witprog, 8, 5, true)?);

    let mut chk_in = bech32_hrp_expand(&hrp_lower);
    chk_in.extend_from_slice(&data);
    chk_in.extend_from_slice(&[0u8; 6]);
    let polymod = bech32_polymod(&chk_in) ^ BECH32M_CONST;
    for i in 0..6 {
        data.push(((polymod >> (5 * (5 - i))) & 31) as u8);
    }

    let mut out = String::with_capacity(hrp_lower.len() + 1 + data.len());
    out.push_str(&hrp_lower);
    out.push('1');
    for &d in &data {
        out.push(BECH32_CHARSET[d as usize] as char);
    }
    Ok(out)
}

/// Decodes and strictly validates a BIP-350 Bech32m SegWit v1..=16 address.
pub fn decode_bech32m(addr: &str) -> Result<(String, u8, Vec<u8>), VerifyError> {
    if addr.len() < 8 || addr.len() > 90 {
        return Err(VerifyError::Bech32mInvalid("invalid length".into()));
    }
    let mut has_lower = false;
    let mut has_upper = false;
    for b in addr.bytes() {
        if !(33..=126).contains(&b) {
            return Err(VerifyError::Bech32mInvalid("invalid ASCII char".into()));
        }
        if b.is_ascii_lowercase() {
            has_lower = true;
        }
        if b.is_ascii_uppercase() {
            has_upper = true;
        }
    }
    if has_lower && has_upper {
        return Err(VerifyError::Bech32mInvalid("mixed case forbidden".into()));
    }
    let lower = addr.to_ascii_lowercase();
    let pos = lower
        .rfind('1')
        .ok_or_else(|| VerifyError::Bech32mInvalid("missing separator '1'".into()))?;
    if pos == 0 || pos + 7 > lower.len() {
        return Err(VerifyError::Bech32mInvalid("invalid separator position".into()));
    }
    let hrp = &lower[..pos];
    let data_part = &lower[pos + 1..];
    let mut data = Vec::with_capacity(data_part.len());
    for b in data_part.bytes() {
        let idx = BECH32_CHARSET
            .iter()
            .position(|&c| c == b)
            .ok_or_else(|| VerifyError::Bech32mInvalid("invalid charset character".into()))?;
        data.push(idx as u8);
    }
    let mut chk_in = bech32_hrp_expand(hrp);
    chk_in.extend_from_slice(&data);
    if bech32_polymod(&chk_in) != BECH32M_CONST {
        return Err(VerifyError::Bech32mInvalid("checksum mismatch".into()));
    }
    let payload = &data[..data.len() - 6];
    if payload.is_empty() {
        return Err(VerifyError::Bech32mInvalid("empty payload".into()));
    }
    let witver = payload[0];
    if !(1..=16).contains(&witver) {
        return Err(VerifyError::Bech32mInvalid(
            "Bech32m witness version must be 1..=16".into(),
        ));
    }
    let witprog = convert_bits(&payload[1..], 5, 8, false)?;
    if !(2..=40).contains(&witprog.len()) {
        return Err(VerifyError::Bech32mInvalid("invalid witness program size".into()));
    }
    Ok((hrp.to_string(), witver, witprog))
}

/// Official BIP-360 P2MR `scriptPubKey`: `OP_2 (0x52) || PUSH32 (0x20) || root`.
pub fn p2mr_script_pubkey(root: &[u8; 32]) -> [u8; 34] {
    let mut spk = [0u8; 34];
    spk[0] = 0x52;
    spk[1] = 0x20;
    spk[2..34].copy_from_slice(root);
    spk
}

/// Official BIP-360 mainnet P2MR Bech32m address (`bc1z...`).
pub fn p2mr_bech32m_address(root: &[u8; 32]) -> Result<String, VerifyError> {
    encode_bech32m("bc", 2, root)
}

// ============================================================================
// 5. Exact Big-Uint Helpers (Zero Truncation for Arbitrary XOF Domains)
// ============================================================================

/// Minimal big-endian unsigned integer represented as base-2^32 limbs (little-endian limb order)
/// for exact counter-mode XOF bit masking, product bounds, and mixed-radix division.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BigUint {
    limbs: Vec<u32>,
}

impl BigUint {
    fn from_u32(v: u32) -> Self {
        if v == 0 {
            Self { limbs: Vec::new() }
        } else {
            Self { limbs: vec![v] }
        }
    }

    fn from_be_bytes(bytes: &[u8]) -> Self {
        let mut limbs = Vec::with_capacity((bytes.len() + 3) / 4);
        let mut idx = bytes.len();
        while idx > 0 {
            let start = idx.saturating_sub(4);
            let mut val = 0u32;
            for &b in &bytes[start..idx] {
                val = (val << 8) | (b as u32);
            }
            limbs.push(val);
            idx = start;
        }
        let mut s = Self { limbs };
        s.trim();
        s
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn bit_len(&self) -> usize {
        if let Some(&top) = self.limbs.last() {
            (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
        } else {
            0
        }
    }

    fn mul_u32(&mut self, rhs: u32) {
        if rhs == 0 || self.is_zero() {
            self.limbs.clear();
            return;
        }
        let mut carry = 0u64;
        for limb in &mut self.limbs {
            let prod = (*limb as u64) * (rhs as u64) + carry;
            *limb = prod as u32;
            carry = prod >> 32;
        }
        if carry > 0 {
            self.limbs.push(carry as u32);
        }
    }

    fn sub_one(&mut self) {
        assert!(!self.is_zero());
        for limb in &mut self.limbs {
            if *limb > 0 {
                *limb -= 1;
                break;
            }
            *limb = u32::MAX;
        }
        self.trim();
    }

    fn mask_low_bits(&mut self, bits: usize) {
        let full_limbs = bits / 32;
        let rem_bits = bits % 32;
        if self.limbs.len() > full_limbs + usize::from(rem_bits > 0) {
            self.limbs.truncate(full_limbs + usize::from(rem_bits > 0));
        }
        if rem_bits > 0 && self.limbs.len() > full_limbs {
            self.limbs[full_limbs] &= (1u32 << rem_bits) - 1;
        }
        self.trim();
    }

    fn is_lt(&self, other: &Self) -> bool {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len() < other.limbs.len();
        }
        for (&a, &b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
            if a != b {
                return a < b;
            }
        }
        false
    }

    fn div_mod_u32(&mut self, d: u32) -> u32 {
        assert!(d > 0);
        let mut rem = 0u64;
        let d64 = d as u64;
        for limb in self.limbs.iter_mut().rev() {
            let cur = (rem << 32) | (*limb as u64);
            *limb = (cur / d64) as u32;
            rem = cur % d64;
        }
        self.trim();
        rem as u32
    }
}

fn product_of_radices(radices: &[u32]) -> BigUint {
    let mut prod = BigUint::from_u32(1);
    for &w in radices {
        prod.mul_u32(w);
    }
    prod
}

/// Exact XOF bit-width `B = bitlen(prod(radices) - 1)` matching Lean `xofBitWidth`.
pub fn xof_bit_width(radices: &[u32]) -> usize {
    let mut prod = product_of_radices(radices);
    if prod.bit_len() <= 1 {
        return 0;
    }
    prod.sub_one();
    prod.bit_len()
}

// ============================================================================
// 6. Hybrid-Radix WOTS+C & Stateful XMSS-WOTS+C Profiles, Signer & Verifier
// ============================================================================

/// Canonical 1-byte profile tags for 33-byte profile-tagged P2MR WOTS+C public keys
/// (`0x21 || profile_tag || pk_seed(16) || pk_root(16) || 0xbc`), matching
/// `bitcoin-p2mr-wotsc/src/script/wotsc.h` bit-for-bit.
pub const PROFILE_TAG_196B: u8 = 0x01;
pub const PROFILE_TAG_211B: u8 = 0x02;
pub const PROFILE_TAG_243B_STRICT: u8 = 0x03;
pub const PROFILE_TAG_XMSS_325B: u8 = 0x04;
pub const PROFILE_TAG_196B_OPT: u8 = 0x05;
pub const PROFILE_TAG_243B_FAST: u8 = 0x06;
pub const PROFILE_TAG_258B_G10: u8 = 0x07;
pub const PROFILE_TAG_259B_FAST: u8 = 0x08;

/// Returns `true` iff `tag` is a recognized P2MR WOTS+C/XMSS profile tag (`0x01..=0x08`).
pub const fn is_valid_profile_tag(tag: u8) -> bool {
    tag >= PROFILE_TAG_196B && tag <= PROFILE_TAG_259B_FAST
}

/// Returns the expected raw wire signature length (without optional 1-byte sighash suffix)
/// for a 33-byte profile-tagged public key tag in `0x01..=0x08`.
pub const fn expected_raw_sig_size_for_tag(tag: u8) -> Option<usize> {
    match tag {
        PROFILE_TAG_196B => Some(196),
        PROFILE_TAG_211B => Some(211),
        PROFILE_TAG_243B_STRICT => Some(243),
        PROFILE_TAG_XMSS_325B => Some(325),
        PROFILE_TAG_196B_OPT => Some(196),
        PROFILE_TAG_243B_FAST => Some(243),
        PROFILE_TAG_258B_G10 => Some(258),
        PROFILE_TAG_259B_FAST => Some(259),
        _ => None,
    }
}

/// Returns `true` iff `len` is one of the 5 length-dispatched raw signature sizes (32-byte untagged mode).
pub const fn is_valid_untagged_raw_sig_size(len: usize) -> bool {
    matches!(len, 196 | 211 | 243 | 259 | 325)
}

/// Returns `true` iff `ht` is a valid explicit (non-default) BIP-341 sighash type byte.
pub const fn is_valid_explicit_bip341_sighash_type(ht: u8) -> bool {
    matches!(ht, 0x01 | 0x02 | 0x03 | 0x81 | 0x82 | 0x83)
}

/// Splits a Tapscript `OP_CHECKSIG_WOTSC` signature into `(raw_sig, hash_type)`, matching
/// `bitcoin-p2mr-wotsc/src/script/wotsc.cpp` `SplitSigAndHashType` bit-for-bit.
///
/// - When `profile_tag` is `None` (32-byte untagged pubkey): length-dispatched over
///   `{196, 211, 243, 259, 325}` (implicit `0x00`) or `+1 B` explicit non-default BIP-341 sighash byte.
/// - When `profile_tag` is `Some(tag)` (33-byte tagged pubkey): enforces exact raw length for `tag`
///   (`0x01..=0x08`) or `+1 B` explicit non-default BIP-341 sighash byte.
/// - Explicit `0x00` (`SIGHASH_DEFAULT`) suffix is strictly rejected (`VerifyError::InvalidSighashType(0x00)`).
pub fn split_sig_and_hash_type(sig: &[u8], profile_tag: Option<u8>) -> Result<(&[u8], u8), VerifyError> {
    if let Some(tag) = profile_tag {
        let expected = expected_raw_sig_size_for_tag(tag).ok_or(VerifyError::InvalidLeafScript)?;
        if sig.len() == expected {
            return Ok((sig, 0x00));
        }
        if sig.len() == expected + 1 {
            let ht = sig[expected];
            if !is_valid_explicit_bip341_sighash_type(ht) {
                return Err(VerifyError::InvalidSighashType(ht));
            }
            return Ok((&sig[..expected], ht));
        }
        return Err(VerifyError::InvalidSignatureLength {
            expected,
            got: sig.len(),
        });
    }

    if is_valid_untagged_raw_sig_size(sig.len()) {
        return Ok((sig, 0x00));
    }
    if !sig.is_empty() && is_valid_untagged_raw_sig_size(sig.len() - 1) {
        let ht = sig[sig.len() - 1];
        if !is_valid_explicit_bip341_sighash_type(ht) {
            return Err(VerifyError::InvalidSighashType(ht));
        }
        return Ok((&sig[..sig.len() - 1], ht));
    }
    Err(VerifyError::InvalidSignatureLength {
        expected: 196,
        got: sig.len(),
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsCProfile {
    pub tag: u8,
    pub id: &'static str,
    pub n_bytes: usize,
    pub radices: &'static [u32],
    pub b_z: usize,
    pub target_sum: u32,
    pub ctr_bytes: usize,
}

impl WotsCProfile {
    pub fn sig_bytes(&self) -> usize {
        self.ctr_bytes + self.radices.len() * self.n_bytes
    }

    pub fn xof_bits(&self) -> usize {
        xof_bit_width(self.radices)
    }

    pub fn max_sum(&self) -> u32 {
        self.radices.iter().map(|&w| w - 1).sum()
    }

    pub fn verif_sha256_ops(&self) -> u32 {
        self.max_sum() - self.target_sum + 2
    }
}

const RADICES_196B: [u32; 12] = [1024; 12];
const RADICES_211B: [u32; 13] = [
    1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 512, 512,
];
const RADICES_243B: [u32; 15] = [
    1024, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512,
];
const RADICES_259B_FAST: [u32; 16] = [256; 16];
const RADICES_196B_OPT: [u32; 12] = [
    1626, 1626, 1626, 1626, 1626, 1626, 1625, 1625, 1625, 1625, 1625, 1625,
];
const RADICES_243B_FAST: [u32; 15] = [
    371, 371, 371, 371, 371, 371, 371, 371, 370, 370, 370, 370, 370, 370, 370,
];
const RADICES_258B_G10: [u32; 16] = [256; 16];

/// Flagship 128/64-bit 1-time UTXO-bound `WOTS+C` (`196 B`, `G <= 2^20`, `5,143` verify ops).
pub const PROFILE_WOTSC_196B: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_196B,
    id: "wotsc_128_196B_g20",
    n_bytes: 16,
    radices: &RADICES_196B,
    b_z: 8,
    target_sum: 7135,
    ctr_bytes: 4,
};

/// Flagship 128/64-bit hybrid `WOTS+C` (`211 B`, `b_z = 0`, `G <= 2^12`, `5,141` verify ops).
pub const PROFILE_WOTSC_211B: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_211B,
    id: "wotsc_128_211B_g12",
    n_bytes: 16,
    radices: &RADICES_211B,
    b_z: 0,
    target_sum: 7136,
    ctr_bytes: 3,
};

/// Flagship 128/64-bit strict-antichain hybrid `WOTS+C` (`243 B`, `B = 140`, `b_z = 0`, `G <= 2^12`).
pub const PROFILE_WOTSC_243B: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_243B_STRICT,
    id: "wotsc_128_strict_243B_g12",
    n_bytes: 16,
    radices: &RADICES_243B,
    b_z: 0,
    target_sum: 6084,
    ctr_bytes: 3,
};

/// Fast-verify 128/64-bit consensus `WOTS+C` (`259 B`, `256x16`, `G <= 2^12`, `1,493` verify ops).
/// Matches `bitcoin-p2mr-wotsc` `PROFILE_WOTSC_259B_FAST` bit-for-bit.
pub const PROFILE_WOTSC_259B_FAST: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_259B_FAST,
    id: "wotsc_128_fast_259B_g12",
    n_bytes: 16,
    radices: &RADICES_259B_FAST,
    b_z: 0,
    target_sum: 2589,
    ctr_bytes: 3,
};

/// Profile `0x05`: Near-optimal 128/64-bit `196 B` hybrid (`1626x6 + 1625x6`, `b_z = 0`, `S = 15,033`,
/// `4,461` chain hashes / `4,463` SHA-256, within `0.79%` of the universal stars-and-bars lower bound `V_SB = 4,426`).
/// Matches `bitcoin-p2mr-wotsc` `PROFILE_WOTSC_196B_OPT` bit-for-bit.
pub const PROFILE_WOTSC_196B_OPT: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_196B_OPT,
    id: "wotsc_128_opt_196B_g20",
    n_bytes: 16,
    radices: &RADICES_196B_OPT,
    b_z: 0,
    target_sum: 15033,
    ctr_bytes: 4,
};

/// Profile `0x06`: Fast-verify 128/64-bit `243 B` hybrid (`371x8 + 370x7`, `b_z = 0`, `S = 3,953`,
/// `1,590` chain hashes / `1,592` SHA-256). Strictly dominates AvilaLabs `266 B / 2,060` on both metrics.
/// Matches `bitcoin-p2mr-wotsc` `PROFILE_WOTSC_243B_FAST` bit-for-bit.
pub const PROFILE_WOTSC_243B_FAST: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_243B_FAST,
    id: "wotsc_128_fast_243B_g16",
    n_bytes: 16,
    radices: &RADICES_243B_FAST,
    b_z: 0,
    target_sum: 3953,
    ctr_bytes: 3,
};

/// Profile `0x07`: Low-grinding fast-verify 128/64-bit `258 B` (`256x16`, `b_z = 0`, `S = 2,278`,
/// `ctr = 2 B`, `G <= 2^10 = 1,024`, `1,802` chain hashes / `1,804` SHA-256).
/// Matches `bitcoin-p2mr-wotsc` `PROFILE_WOTSC_258B_G10` bit-for-bit.
pub const PROFILE_WOTSC_258B_G10: WotsCProfile = WotsCProfile {
    tag: PROFILE_TAG_258B_G10,
    id: "wotsc_128_fast_258B_g10",
    n_bytes: 16,
    radices: &RADICES_258B_G10,
    b_z: 0,
    target_sum: 2278,
    ctr_bytes: 2,
};

/// Stateful `XMSS-WOTS+C` (`q = 256`, `h = 8`) over `PROFILE_WOTSC_196B`: `1 + 196 + 8*16 = 325 B`.
pub const XMSS_Q256_HEIGHT: usize = 8;
pub const XMSS_Q256_SIG_BYTES: usize = 1 + 196 + XMSS_Q256_HEIGHT * 16;

fn chain_step(pk_seed: &[u8], chain_idx: u16, step: u16, n: usize, x: &[u8]) -> Vec<u8> {
    let mut h = Sha256::new();
    h.update(b"WOTSC_F");
    h.update(pk_seed);
    h.update(&chain_idx.to_be_bytes());
    h.update(&step.to_be_bytes());
    h.update(x);
    h.finalize()[..n].to_vec()
}

fn chain_iter(pk_seed: &[u8], chain_idx: u16, start_step: u32, count: u32, n: usize, x: &[u8]) -> Vec<u8> {
    let mut cur = x.to_vec();
    for offset in 0..count {
        cur = chain_step(pk_seed, chain_idx, (start_step + offset) as u16, n, &cur);
    }
    cur
}

fn derive_sk(sk_seed: &[u8], pk_seed: &[u8], chain_idx: u16, n: usize) -> Vec<u8> {
    let mut h = Sha256::new();
    h.update(b"WOTSC_SK");
    h.update(sk_seed);
    h.update(pk_seed);
    h.update(&chain_idx.to_be_bytes());
    h.finalize()[..n].to_vec()
}

fn compress_pk(pk_seed: &[u8], tips: &[Vec<u8>], n: usize) -> Vec<u8> {
    let mut h = Sha256::new();
    h.update(b"WOTSC_PK");
    h.update(pk_seed);
    for tip in tips {
        h.update(tip);
    }
    h.finalize()[..n].to_vec()
}

/// Counter-mode `SHA-256` XOF digest decoder matching Lean `P2MRVerifier.decodeDigestXOF` bit-for-bit.
pub fn decode_wotsc_digest_xof(
    radices: &[u32],
    b_z: usize,
    target_sum: u32,
    pk_seed: &[u8],
    msg: &[u8],
    ctr: u32,
) -> Option<Vec<u32>> {
    let xof_b = xof_bit_width(radices);
    let total_bits = xof_b + b_z;
    let num_blocks = (total_bits + 255) / 256;
    let mut xof_bytes = Vec::with_capacity(num_blocks * 32);
    for j in 0..num_blocks {
        let mut h = Sha256::new();
        h.update(b"WOTSC_MSG");
        h.update(pk_seed);
        h.update(msg);
        h.update(&ctr.to_be_bytes());
        h.update(&[j as u8]);
        xof_bytes.extend_from_slice(&h.finalize());
    }
    let mut raw = BigUint::from_be_bytes(&xof_bytes);
    raw.mask_low_bits(total_bits);

    // 1. Check b_z leading zero bits: raw >> xof_b == 0 <=> raw.bit_len() <= xof_b
    if raw.bit_len() > xof_b {
        return None;
    }
    // 2. Exact rejection sampling onto {0, ..., prod(radices) - 1}
    let w_prod = product_of_radices(radices);
    if !raw.is_lt(&w_prod) {
        return None;
    }
    // 3. Mixed-radix digit extraction and exact fixed-sum check
    let mut digits = Vec::with_capacity(radices.len());
    let mut sum = 0u32;
    for &w in radices {
        let d = raw.div_mod_u32(w);
        sum += d;
        digits.push(d);
    }
    if !raw.is_zero() || sum != target_sum {
        return None;
    }
    Some(digits)
}

/// Generates a `WOTS+C` public-key root (`n_bytes`) from `(sk_seed, pk_seed)`.
pub fn wotsc_keygen(
    radices: &[u32],
    n_bytes: usize,
    sk_seed: &[u8],
    pk_seed: &[u8],
) -> Vec<u8> {
    let mut tips = Vec::with_capacity(radices.len());
    for (i, &w) in radices.iter().enumerate() {
        let sk = derive_sk(sk_seed, pk_seed, i as u16, n_bytes);
        let tip = chain_iter(pk_seed, i as u16, 0, w - 1, n_bytes, &sk);
        tips.push(tip);
    }
    compress_pk(pk_seed, &tips, n_bytes)
}

/// Deterministically signs `msg` with the smallest valid counter `ctr` in `0..max_ctr`.
/// Returns `(ctr, digits, chains)`.
pub fn wotsc_sign_raw(
    radices: &[u32],
    b_z: usize,
    target_sum: u32,
    n_bytes: usize,
    sk_seed: &[u8],
    pk_seed: &[u8],
    msg: &[u8],
    max_ctr: u32,
) -> Result<(u32, Vec<u32>, Vec<Vec<u8>>), VerifyError> {
    for ctr in 0..max_ctr {
        if let Some(digits) = decode_wotsc_digest_xof(radices, b_z, target_sum, pk_seed, msg, ctr) {
            let mut chains = Vec::with_capacity(radices.len());
            for (i, &d) in digits.iter().enumerate() {
                let sk = derive_sk(sk_seed, pk_seed, i as u16, n_bytes);
                let sig_i = chain_iter(pk_seed, i as u16, 0, d, n_bytes, &sk);
                chains.push(sig_i);
            }
            return Ok((ctr, digits, chains));
        }
    }
    Err(VerifyError::SigningBudgetExhausted)
}

/// Verifies a raw `WOTS+C` signature `(ctr, chains)` against `(pk_seed, pk_root, msg)`.
pub fn wotsc_verify_raw(
    radices: &[u32],
    b_z: usize,
    target_sum: u32,
    n_bytes: usize,
    pk_seed: &[u8],
    pk_root: &[u8],
    msg: &[u8],
    ctr: u32,
    chains: &[Vec<u8>],
) -> Result<Vec<u32>, VerifyError> {
    if chains.len() != radices.len() || chains.iter().any(|c| c.len() != n_bytes) {
        return Err(VerifyError::InvalidSignatureLength {
            expected: radices.len() * n_bytes,
            got: chains.iter().map(Vec::len).sum(),
        });
    }
    let digits = decode_wotsc_digest_xof(radices, b_z, target_sum, pk_seed, msg, ctr)
        .ok_or(VerifyError::XofDecodeRejected)?;
    let mut tips = Vec::with_capacity(radices.len());
    for (i, (&w, &d)) in radices.iter().zip(digits.iter()).enumerate() {
        let rem = (w - 1) - d;
        let tip = chain_iter(pk_seed, i as u16, d, rem, n_bytes, &chains[i]);
        tips.push(tip);
    }
    let computed_root = compress_pk(pk_seed, &tips, n_bytes);
    if computed_root != pk_root {
        return Err(VerifyError::PublicKeyMismatch);
    }
    Ok(digits)
}

/// Serializes `(ctr, chains)` into exact BIP wire format (`ctr_bytes` BE || `chains`).
pub fn encode_wotsc_sig(profile: &WotsCProfile, ctr: u32, chains: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::with_capacity(profile.sig_bytes());
    let be = ctr.to_be_bytes();
    out.extend_from_slice(&be[4 - profile.ctr_bytes..4]);
    for c in chains {
        out.extend_from_slice(c);
    }
    out
}

/// Deserializes wire-encoded `WOTS+C` signature into `(ctr, chains)`.
pub fn decode_wotsc_sig(profile: &WotsCProfile, sig: &[u8]) -> Result<(u32, Vec<Vec<u8>>), VerifyError> {
    if sig.len() != profile.sig_bytes() {
        return Err(VerifyError::InvalidSignatureLength {
            expected: profile.sig_bytes(),
            got: sig.len(),
        });
    }
    let mut ctr_buf = [0u8; 4];
    ctr_buf[4 - profile.ctr_bytes..4].copy_from_slice(&sig[..profile.ctr_bytes]);
    let ctr = u32::from_be_bytes(ctr_buf);
    let mut chains = Vec::with_capacity(profile.radices.len());
    let mut off = profile.ctr_bytes;
    for _ in 0..profile.radices.len() {
        chains.push(sig[off..off + profile.n_bytes].to_vec());
        off += profile.n_bytes;
    }
    Ok((ctr, chains))
}

/// Signs `msg` under a flagship `WotsCProfile`, returning exact wire bytes (`196`/`211`/`243` B).
pub fn wotsc_sign_wire(
    profile: &WotsCProfile,
    sk_seed: &[u8; 16],
    pk_seed: &[u8; 16],
    msg: &[u8; 32],
) -> Result<(Vec<u8>, u32, Vec<u32>), VerifyError> {
    let max_ctr = if profile.ctr_bytes >= 4 {
        1u32 << 24
    } else {
        1u32 << (8 * profile.ctr_bytes)
    };
    let (ctr, digits, chains) = wotsc_sign_raw(
        profile.radices,
        profile.b_z,
        profile.target_sum,
        profile.n_bytes,
        sk_seed,
        pk_seed,
        msg,
        max_ctr,
    )?;
    Ok((encode_wotsc_sig(profile, ctr, &chains), ctr, digits))
}

/// Verifies a wire-encoded `WOTS+C` signature (`196`/`211`/`243` B).
pub fn wotsc_verify_wire(
    profile: &WotsCProfile,
    pk_seed: &[u8; 16],
    pk_root: &[u8; 16],
    msg: &[u8; 32],
    sig: &[u8],
) -> Result<Vec<u32>, VerifyError> {
    let (ctr, chains) = decode_wotsc_sig(profile, sig)?;
    wotsc_verify_raw(
        profile.radices,
        profile.b_z,
        profile.target_sum,
        profile.n_bytes,
        pk_seed,
        pk_root,
        msg,
        ctr,
        &chains,
    )
}

// --- Stateful XMSS-WOTS+C (h = 8, q = 256, 325 B) ---

fn xmss_leaf_sk_seed(master_sk: &[u8; 16], pk_seed: &[u8; 16], leaf_idx: u32) -> [u8; 16] {
    let mut h = Sha256::new();
    h.update(b"XMSS_LEAF_SK");
    h.update(master_sk);
    h.update(pk_seed);
    h.update(&leaf_idx.to_be_bytes());
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[..16]);
    out
}

fn xmss_leaf_hash(pk_seed: &[u8; 16], leaf_idx: u32, wots_root: &[u8; 16]) -> [u8; 16] {
    let mut h = Sha256::new();
    h.update(b"XMSS_LEAF");
    h.update(pk_seed);
    h.update(&leaf_idx.to_be_bytes());
    h.update(wots_root);
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[..16]);
    out
}

fn xmss_node_hash(
    pk_seed: &[u8; 16],
    level: u8,
    pos: u32,
    left: &[u8; 16],
    right: &[u8; 16],
) -> [u8; 16] {
    let mut h = Sha256::new();
    h.update(b"XMSS_NODE");
    h.update(pk_seed);
    h.update(&[level]);
    h.update(&pos.to_be_bytes());
    h.update(left);
    h.update(right);
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[..16]);
    out
}

/// Computes an XMSS-WOTS+C authentication root from a leaf `wots_root`, `leaf_idx`, and `auth_path`.
pub fn xmss_fold_auth_path(
    pk_seed: &[u8; 16],
    leaf_idx: u32,
    wots_root: &[u8; 16],
    auth_path: &[[u8; 16]],
) -> [u8; 16] {
    let mut cur = xmss_leaf_hash(pk_seed, leaf_idx, wots_root);
    let mut idx = leaf_idx;
    for (lvl, sib) in auth_path.iter().enumerate() {
        let level = (lvl + 1) as u8;
        let parent_pos = idx >> 1;
        cur = if (idx & 1) == 0 {
            xmss_node_hash(pk_seed, level, parent_pos, &cur, sib)
        } else {
            xmss_node_hash(pk_seed, level, parent_pos, sib, &cur)
        };
        idx = parent_pos;
    }
    cur
}

/// Builds a complete stateful `XMSS-WOTS+C` tree of height `height` (e.g. `height = 8` for `q = 256`).
/// Returns `(pk_root, leaves_level0)` where `leaves_level0.len() == 1 << height`.
pub fn xmss_keygen(
    height: usize,
    master_sk: &[u8; 16],
    pk_seed: &[u8; 16],
) -> ([u8; 16], Vec<[u8; 16]>) {
    let num_leaves = 1usize << height;
    let mut leaves = Vec::with_capacity(num_leaves);
    for idx in 0..num_leaves {
        let leaf_sk = xmss_leaf_sk_seed(master_sk, pk_seed, idx as u32);
        let wr_vec = wotsc_keygen(PROFILE_WOTSC_196B.radices, 16, &leaf_sk, pk_seed);
        let mut wr = [0u8; 16];
        wr.copy_from_slice(&wr_vec);
        leaves.push(xmss_leaf_hash(pk_seed, idx as u32, &wr));
    }
    let mut level_nodes = leaves.clone();
    for lvl in 1..=height {
        let mut next = Vec::with_capacity(level_nodes.len() / 2);
        for (pos, pair) in level_nodes.chunks_exact(2).enumerate() {
            next.push(xmss_node_hash(pk_seed, lvl as u8, pos as u32, &pair[0], &pair[1]));
        }
        level_nodes = next;
    }
    (level_nodes[0], leaves)
}

/// Signs `msg` at leaf `leaf_idx` of an `XMSS-WOTS+C` (`h = 8`, `q = 256`) tree, returning `325 B` wire sig.
pub fn xmss_sign_q256(
    master_sk: &[u8; 16],
    pk_seed: &[u8; 16],
    leaf_idx: u8,
    leaves_level0: &[[u8; 16]],
    msg: &[u8; 32],
) -> Result<Vec<u8>, VerifyError> {
    if leaves_level0.len() != (1usize << XMSS_Q256_HEIGHT) {
        return Err(VerifyError::XmssLeafOutOfRange);
    }
    let leaf_sk = xmss_leaf_sk_seed(master_sk, pk_seed, leaf_idx as u32);
    let (wots_sig, _, _) = wotsc_sign_wire(&PROFILE_WOTSC_196B, &leaf_sk, pk_seed, msg)?;
    let mut level_nodes = leaves_level0.to_vec();
    let mut idx = leaf_idx as usize;
    let mut out = Vec::with_capacity(XMSS_Q256_SIG_BYTES);
    out.push(leaf_idx);
    out.extend_from_slice(&wots_sig);
    for lvl in 1..=XMSS_Q256_HEIGHT {
        let sib = level_nodes[idx ^ 1];
        out.extend_from_slice(&sib);
        let mut next = Vec::with_capacity(level_nodes.len() / 2);
        for (pos, pair) in level_nodes.chunks_exact(2).enumerate() {
            next.push(xmss_node_hash(pk_seed, lvl as u8, pos as u32, &pair[0], &pair[1]));
        }
        level_nodes = next;
        idx >>= 1;
    }
    Ok(out)
}

/// Verifies a `325 B` stateful `XMSS-WOTS+C` (`q = 256`, `h = 8`) wire signature.
pub fn xmss_verify_q256(
    pk_seed: &[u8; 16],
    pk_root: &[u8; 16],
    msg: &[u8; 32],
    sig: &[u8],
) -> Result<(), VerifyError> {
    if sig.len() != XMSS_Q256_SIG_BYTES {
        return Err(VerifyError::InvalidSignatureLength {
            expected: XMSS_Q256_SIG_BYTES,
            got: sig.len(),
        });
    }
    let leaf_idx = sig[0] as u32;
    let wots_sig = &sig[1..197];
    let (ctr, chains) = decode_wotsc_sig(&PROFILE_WOTSC_196B, wots_sig)?;
    let digits = decode_wotsc_digest_xof(
        PROFILE_WOTSC_196B.radices,
        PROFILE_WOTSC_196B.b_z,
        PROFILE_WOTSC_196B.target_sum,
        pk_seed,
        msg,
        ctr,
    )
    .ok_or(VerifyError::XofDecodeRejected)?;
    let mut tips = Vec::with_capacity(PROFILE_WOTSC_196B.radices.len());
    for (i, (&w, &d)) in PROFILE_WOTSC_196B.radices.iter().zip(digits.iter()).enumerate() {
        let rem = (w - 1) - d;
        tips.push(chain_iter(pk_seed, i as u16, d, rem, 16, &chains[i]));
    }
    let wr_vec = compress_pk(pk_seed, &tips, 16);
    let mut wots_root = [0u8; 16];
    wots_root.copy_from_slice(&wr_vec);

    let mut auth_path = Vec::with_capacity(XMSS_Q256_HEIGHT);
    for l in 0..XMSS_Q256_HEIGHT {
        let mut node = [0u8; 16];
        node.copy_from_slice(&sig[197 + 16 * l..197 + 16 * (l + 1)]);
        auth_path.push(node);
    }
    let computed_root = xmss_fold_auth_path(pk_seed, leaf_idx, &wots_root, &auth_path);
    if &computed_root != pk_root {
        return Err(VerifyError::PublicKeyMismatch);
    }
    Ok(())
}

// ============================================================================
// 7. BIP-360 P2MR Script-Tree Validation, BIP-341 TapSighash & Weight Engine
// ============================================================================

/// Builds the 34-byte untagged P2MR leaf script `<32B PK> OP_CHECKSIG_WOTSC`.
pub fn build_wotsc_leaf_script(pk_seed: &[u8; 16], pk_root: &[u8; 16]) -> [u8; 34] {
    let mut s = [0u8; 34];
    s[0] = 0x20;
    s[1..17].copy_from_slice(pk_seed);
    s[17..33].copy_from_slice(pk_root);
    s[33] = OP_CHECKSIG_WOTSC;
    s
}

/// Builds the 35-byte profile-tagged P2MR leaf script `<33B tagged PK> OP_CHECKSIG_WOTSC`
/// (`0x21 || profile_tag || pk_seed(16) || pk_root(16) || 0xbc`), matching `bitcoin-p2mr-wotsc`.
pub fn build_wotsc_tagged_leaf_script(
    profile_tag: u8,
    pk_seed: &[u8; 16],
    pk_root: &[u8; 16],
) -> Result<[u8; 35], VerifyError> {
    if !is_valid_profile_tag(profile_tag) {
        return Err(VerifyError::InvalidLeafScript);
    }
    let mut s = [0u8; 35];
    s[0] = 0x21;
    s[1] = profile_tag;
    s[2..18].copy_from_slice(pk_seed);
    s[18..34].copy_from_slice(pk_root);
    s[34] = OP_CHECKSIG_WOTSC;
    Ok(s)
}

/// Parses either a 34-byte untagged leaf script (`0x20 || pk_seed || pk_root || 0xbc`)
/// or a 35-byte profile-tagged leaf script (`0x21 || tag || pk_seed || pk_root || 0xbc`),
/// validating `tag ∈ {0x01..=0x08}` when present.
pub fn parse_wotsc_leaf_script(
    leaf_script: &[u8],
) -> Result<(Option<u8>, [u8; 16], [u8; 16]), VerifyError> {
    let mut pk_seed = [0u8; 16];
    let mut pk_root = [0u8; 16];
    if leaf_script.len() == 34 && leaf_script[0] == 0x20 && leaf_script[33] == OP_CHECKSIG_WOTSC {
        pk_seed.copy_from_slice(&leaf_script[1..17]);
        pk_root.copy_from_slice(&leaf_script[17..33]);
        Ok((None, pk_seed, pk_root))
    } else if leaf_script.len() == 35
        && leaf_script[0] == 0x21
        && leaf_script[34] == OP_CHECKSIG_WOTSC
        && is_valid_profile_tag(leaf_script[1])
    {
        pk_seed.copy_from_slice(&leaf_script[2..18]);
        pk_root.copy_from_slice(&leaf_script[18..34]);
        Ok((Some(leaf_script[1]), pk_seed, pk_root))
    } else {
        Err(VerifyError::InvalidLeafScript)
    }
}

/// Verifies an official BIP-360 v0.13.0 P2MR control block against `expected_root` and `leaf_script`.
/// Enforces BIP-360 v0.13.0's mandatory control-byte LSB rule (`(control_block[0] & 0x01) == 1`,
/// e.g. `0xc1` for Tapscript leaf version `0xc0`, matching `bitcoin/bips` `bip-0360.mediawiki` and `interpreter.cpp`).
pub fn verify_p2mr_control_block(
    expected_root: &[u8; 32],
    leaf_script: &[u8],
    control_block: &[u8],
) -> Result<[u8; 32], VerifyError> {
    if control_block.is_empty() || (control_block.len() - 1) % 32 != 0 {
        return Err(VerifyError::InvalidControlBlock);
    }
    if (control_block[0] & 0x01) != 1 {
        return Err(VerifyError::InvalidControlBlock);
    }
    let depth = (control_block.len() - 1) / 32;
    if depth > 128 {
        return Err(VerifyError::InvalidControlBlock);
    }
    let leaf_version = control_block[0] & 0xfe;
    let leaf_hash = tap_leaf_hash(leaf_version, leaf_script);
    let mut cur = leaf_hash;
    for d in 0..depth {
        let mut sib = [0u8; 32];
        sib.copy_from_slice(&control_block[1 + 32 * d..1 + 32 * (d + 1)]);
        cur = tap_branch_hash(&cur, &sib);
    }
    if &cur != expected_root {
        return Err(VerifyError::MerkleCommitmentMismatch);
    }
    Ok(leaf_hash)
}

#[derive(Clone, Debug)]
pub struct TxOut {
    pub value_sats: u64,
    pub script_pubkey: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct TxIn {
    pub prev_txid_le: [u8; 32],
    pub prev_vout: u32,
    pub sequence: u32,
    pub spent_value_sats: u64,
    pub spent_script_pubkey: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct P2mrTx {
    pub version: i32,
    pub locktime: u32,
    pub inputs: Vec<TxIn>,
    pub outputs: Vec<TxOut>,
}

impl P2mrTx {
    /// Serializes the base (non-witness) Bitcoin transaction bytes.
    pub fn serialize_non_witness(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_le_bytes());
        out.extend_from_slice(&encode_compact_size(self.inputs.len() as u64));
        for inp in &self.inputs {
            out.extend_from_slice(&inp.prev_txid_le);
            out.extend_from_slice(&inp.prev_vout.to_le_bytes());
            out.push(0x00); // empty scriptSig for SegWit v2 P2MR
            out.extend_from_slice(&inp.sequence.to_le_bytes());
        }
        out.extend_from_slice(&encode_compact_size(self.outputs.len() as u64));
        for o in &self.outputs {
            out.extend_from_slice(&o.value_sats.to_le_bytes());
            out.extend_from_slice(&encode_compact_size(o.script_pubkey.len() as u64));
            out.extend_from_slice(&o.script_pubkey);
        }
        out.extend_from_slice(&self.locktime.to_le_bytes());
        out
    }

    /// Computes exact BIP-341 / BIP-342 / BIP-360 script-path `TapSighash` (`ext_flag = 1`,
    /// `hash_type ∈ {0x00 (SIGHASH_DEFAULT), 0x01 (SIGHASH_ALL)}`).
    pub fn compute_tap_sighash_script_path(
        &self,
        input_index: usize,
        tapleaf_hash: &[u8; 32],
        hash_type: u8,
    ) -> Result<[u8; 32], VerifyError> {
        if hash_type != 0x00 && hash_type != 0x01 {
            return Err(VerifyError::InvalidSighashType(hash_type));
        }
        let mut h_prev = Sha256::new();
        let mut h_amt = Sha256::new();
        let mut h_spk = Sha256::new();
        let mut h_seq = Sha256::new();
        for inp in &self.inputs {
            h_prev.update(&inp.prev_txid_le);
            h_prev.update(&inp.prev_vout.to_le_bytes());
            h_amt.update(&inp.spent_value_sats.to_le_bytes());
            h_spk.update(&encode_compact_size(inp.spent_script_pubkey.len() as u64));
            h_spk.update(&inp.spent_script_pubkey);
            h_seq.update(&inp.sequence.to_le_bytes());
        }
        let mut h_out = Sha256::new();
        for o in &self.outputs {
            h_out.update(&o.value_sats.to_le_bytes());
            h_out.update(&encode_compact_size(o.script_pubkey.len() as u64));
            h_out.update(&o.script_pubkey);
        }

        let mut msg = Vec::with_capacity(206);
        msg.push(0x00); // epoch
        msg.push(hash_type); // SIGHASH_DEFAULT = 0x00
        msg.extend_from_slice(&self.version.to_le_bytes());
        msg.extend_from_slice(&self.locktime.to_le_bytes());
        msg.extend_from_slice(&h_prev.finalize());
        msg.extend_from_slice(&h_amt.finalize());
        msg.extend_from_slice(&h_spk.finalize());
        msg.extend_from_slice(&h_seq.finalize());
        msg.extend_from_slice(&h_out.finalize());
        msg.push(0x02); // spend_type = ext_flag(1) << 1 | annex(0)
        msg.extend_from_slice(&(input_index as u32).to_le_bytes());
        msg.extend_from_slice(tapleaf_hash);
        msg.push(0x00); // key_version
        msg.extend_from_slice(&0xffff_ffffu32.to_le_bytes()); // codesep_pos
        Ok(tap_sighash(&msg))
    }
}

/// Exact BIP-141 witness byte length (including 2-byte SegWit marker+flag) for a 1-input witness stack.
pub fn serialized_witness_bytes(witness_stack: &[Vec<u8>]) -> usize {
    let mut len = 2 + compact_size_len(witness_stack.len() as u64);
    for item in witness_stack {
        len += compact_size_len(item.len() as u64) + item.len();
    }
    len
}

/// Exact BIP-141 transaction weight units (`4 * non_witness + witness`) and virtual bytes (`ceil(wu / 4)`).
pub fn tx_weight_and_vbytes(non_witness_bytes: usize, witness_bytes: usize) -> (usize, usize) {
    let wu = 4 * non_witness_bytes + witness_bytes;
    let vb = (wu + 3) / 4;
    (wu, vb)
}

/// End-to-end BIP-360 P2MR + `OP_CHECKSIG_WOTSC` witness validation.
/// Matches `bitcoin-p2mr-wotsc/src/script/wotsc.cpp` (`SplitSigAndHashType` + `VerifySignature`)
/// across ALL 8 profiles (`0x01`–`0x08`):
/// - 34-byte leaf script (`0x20 || pk_seed(16) || pk_root(16) || 0xbc`): length-based dispatch over
///   `{196, 211, 243, 259, 325}` B (plus optional `+1 B` non-default BIP-341 sighash suffix).
/// - 35-byte leaf script (`0x21 || profile_tag(1) || pk_seed(16) || pk_root(16) || 0xbc`): explicit
///   profile-tag dispatch across `0x01..=0x08` (plus optional `+1 B` non-default BIP-341 sighash suffix).
pub fn verify_p2mr_wotsc_witness(
    script_pubkey: &[u8],
    witness_stack: &[Vec<u8>],
    sighash: &[u8; 32],
) -> Result<&'static str, VerifyError> {
    if script_pubkey.len() != 34 || script_pubkey[0] != 0x52 || script_pubkey[1] != 0x20 {
        return Err(VerifyError::InvalidScriptPubKey);
    }
    if witness_stack.len() != 3 {
        return Err(VerifyError::InvalidWitnessStack);
    }
    let mut expected_root = [0u8; 32];
    expected_root.copy_from_slice(&script_pubkey[2..34]);

    let sig = &witness_stack[0];
    let leaf_script = &witness_stack[1];
    let control_block = &witness_stack[2];

    let _leaf_hash = verify_p2mr_control_block(&expected_root, leaf_script, control_block)?;
    if (control_block[0] & 0xfe) != TAPSCRIPT_LEAF_VERSION {
        return Err(VerifyError::InvalidControlBlock);
    }

    let (opt_tag, pk_seed, pk_root) = parse_wotsc_leaf_script(leaf_script)?;
    let (raw_sig, _hash_type) = split_sig_and_hash_type(sig, opt_tag)?;

    if let Some(tag) = opt_tag {
        match tag {
            PROFILE_TAG_196B => {
                wotsc_verify_wire(&PROFILE_WOTSC_196B, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_196B.id)
            }
            PROFILE_TAG_211B => {
                wotsc_verify_wire(&PROFILE_WOTSC_211B, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_211B.id)
            }
            PROFILE_TAG_243B_STRICT => {
                wotsc_verify_wire(&PROFILE_WOTSC_243B, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_243B.id)
            }
            PROFILE_TAG_XMSS_325B => {
                xmss_verify_q256(&pk_seed, &pk_root, sighash, raw_sig)?;
                Ok("xmss_wotsc_128_q256_325B")
            }
            PROFILE_TAG_196B_OPT => {
                wotsc_verify_wire(&PROFILE_WOTSC_196B_OPT, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_196B_OPT.id)
            }
            PROFILE_TAG_243B_FAST => {
                wotsc_verify_wire(&PROFILE_WOTSC_243B_FAST, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_243B_FAST.id)
            }
            PROFILE_TAG_258B_G10 => {
                wotsc_verify_wire(&PROFILE_WOTSC_258B_G10, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_258B_G10.id)
            }
            PROFILE_TAG_259B_FAST => {
                wotsc_verify_wire(&PROFILE_WOTSC_259B_FAST, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_259B_FAST.id)
            }
            _ => Err(VerifyError::InvalidLeafScript),
        }
    } else {
        match raw_sig.len() {
            196 => {
                wotsc_verify_wire(&PROFILE_WOTSC_196B, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_196B.id)
            }
            211 => {
                wotsc_verify_wire(&PROFILE_WOTSC_211B, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_211B.id)
            }
            243 => {
                wotsc_verify_wire(&PROFILE_WOTSC_243B, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_243B.id)
            }
            259 => {
                wotsc_verify_wire(&PROFILE_WOTSC_259B_FAST, &pk_seed, &pk_root, sighash, raw_sig)?;
                Ok(PROFILE_WOTSC_259B_FAST.id)
            }
            325 => {
                xmss_verify_q256(&pk_seed, &pk_root, sighash, raw_sig)?;
                Ok("xmss_wotsc_128_q256_325B")
            }
            other => Err(VerifyError::InvalidSignatureLength {
                expected: 196,
                got: other,
            }),
        }
    }
}

/// Explicit-profile BIP-360 P2MR witness verification (supports both 34-byte untagged and
/// matching 35-byte profile-tagged leaf scripts, matching `bitcoin-p2mr-wotsc` `VerifyProfile`).
pub fn verify_p2mr_wotsc_witness_profile(
    profile: &WotsCProfile,
    script_pubkey: &[u8],
    witness_stack: &[Vec<u8>],
    sighash: &[u8; 32],
) -> Result<&'static str, VerifyError> {
    if script_pubkey.len() != 34 || script_pubkey[0] != 0x52 || script_pubkey[1] != 0x20 {
        return Err(VerifyError::InvalidScriptPubKey);
    }
    if witness_stack.len() != 3 {
        return Err(VerifyError::InvalidWitnessStack);
    }
    let mut expected_root = [0u8; 32];
    expected_root.copy_from_slice(&script_pubkey[2..34]);

    let sig = &witness_stack[0];
    let leaf_script = &witness_stack[1];
    let control_block = &witness_stack[2];

    let _leaf_hash = verify_p2mr_control_block(&expected_root, leaf_script, control_block)?;
    if (control_block[0] & 0xfe) != TAPSCRIPT_LEAF_VERSION {
        return Err(VerifyError::InvalidControlBlock);
    }

    let (opt_tag, pk_seed, pk_root) = parse_wotsc_leaf_script(leaf_script)?;
    if let Some(tag) = opt_tag {
        if tag != profile.tag {
            return Err(VerifyError::InvalidLeafScript);
        }
    }
    let (raw_sig, _hash_type) = split_sig_and_hash_type(sig, Some(profile.tag))?;

    wotsc_verify_wire(profile, &pk_seed, &pk_root, sighash, raw_sig)?;
    Ok(profile.id)
}

/// Exact BIP-360 P2MR 1-in, 2-out weight calculation matching Lean `Bip360Economics.p2mrWeight`.
pub fn p2mr_model_weight_wu(sig_bytes: usize, pk_bytes: usize, merkle_depth: usize) -> usize {
    let push_oh = if pk_bytes <= 75 {
        1
    } else if pk_bytes <= 255 {
        2
    } else {
        3
    };
    let leaf_len = push_oh + pk_bytes + 1;
    let cb_len = 1 + 32 * merkle_depth;
    let wit = 2
        + 1
        + compact_size_len(sig_bytes as u64)
        + sig_bytes
        + compact_size_len(leaf_len as u64)
        + leaf_len
        + compact_size_len(cb_len as u64)
        + cb_len;
    4 * 137 + wit
}

// ============================================================================
// 8. Minimal Zero-Dependency JSON Parser (for Vector Verification)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    pub fn as_obj(&self) -> Result<&BTreeMap<String, JsonValue>, VerifyError> {
        match self {
            JsonValue::Object(m) => Ok(m),
            _ => Err(VerifyError::JsonError("expected JSON object".into())),
        }
    }

    pub fn as_arr(&self) -> Result<&[JsonValue], VerifyError> {
        match self {
            JsonValue::Array(a) => Ok(a),
            _ => Err(VerifyError::JsonError("expected JSON array".into())),
        }
    }

    pub fn as_str(&self) -> Result<&str, VerifyError> {
        match self {
            JsonValue::Str(s) => Ok(s),
            _ => Err(VerifyError::JsonError("expected JSON string".into())),
        }
    }

    pub fn as_i64(&self) -> Result<i64, VerifyError> {
        match self {
            JsonValue::Int(v) => Ok(*v),
            _ => Err(VerifyError::JsonError("expected JSON integer".into())),
        }
    }

    pub fn as_u64(&self) -> Result<u64, VerifyError> {
        let v = self.as_i64()?;
        if v < 0 {
            return Err(VerifyError::JsonError("expected non-negative integer".into()));
        }
        Ok(v as u64)
    }

    pub fn as_bool(&self) -> Result<bool, VerifyError> {
        match self {
            JsonValue::Bool(b) => Ok(*b),
            _ => Err(VerifyError::JsonError("expected JSON bool".into())),
        }
    }

    pub fn get(&self, key: &str) -> Result<&JsonValue, VerifyError> {
        self.as_obj()?
            .get(key)
            .ok_or_else(|| VerifyError::JsonError(format!("missing key '{key}'")))
    }
}

pub fn parse_json(src: &str) -> Result<JsonValue, VerifyError> {
    let mut p = JsonParser {
        bytes: src.as_bytes(),
        pos: 0,
    };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(VerifyError::JsonError("trailing bytes after JSON".into()));
    }
    Ok(val)
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonValue, VerifyError> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => Ok(JsonValue::Str(self.parse_string()?)),
            Some(b't') => {
                self.expect_lit(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                Ok(JsonValue::Null)
            }
            Some(b'-') | Some(b'0'..=b'9') => self.parse_int(),
            _ => Err(VerifyError::JsonError(format!(
                "unexpected token at offset {}",
                self.pos
            ))),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), VerifyError> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(VerifyError::JsonError("invalid literal".into()))
        }
    }

    fn parse_string(&mut self) -> Result<String, VerifyError> {
        if self.peek() != Some(b'"') {
            return Err(VerifyError::JsonError("expected '\"'".into()));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            } else if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err(VerifyError::JsonError("unterminated escape".into()));
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err(VerifyError::JsonError("short \\u escape".into()));
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| VerifyError::JsonError("bad utf8 in \\u".into()))?;
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| VerifyError::JsonError("bad hex in \\u".into()))?;
                        self.pos += 4;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    _ => return Err(VerifyError::JsonError("unknown escape".into())),
                }
            } else {
                let start = self.pos - 1;
                // Handle multi-byte UTF-8 safely
                let ch_len = if b < 0x80 {
                    1
                } else if b & 0xe0 == 0xc0 {
                    2
                } else if b & 0xf0 == 0xe0 {
                    3
                } else {
                    4
                };
                if start + ch_len > self.bytes.len() {
                    return Err(VerifyError::JsonError("truncated UTF-8".into()));
                }
                let s = std::str::from_utf8(&self.bytes[start..start + ch_len])
                    .map_err(|_| VerifyError::JsonError("invalid UTF-8".into()))?;
                out.push_str(s);
                self.pos = start + ch_len;
            }
        }
        Err(VerifyError::JsonError("unterminated string".into()))
    }

    fn parse_int(&mut self) -> Result<JsonValue, VerifyError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(b'0'..=b'9') = self.peek() {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| VerifyError::JsonError("invalid int bytes".into()))?;
        let v = s
            .parse::<i64>()
            .map_err(|_| VerifyError::JsonError(format!("invalid integer '{s}'")))?;
        Ok(JsonValue::Int(v))
    }

    fn parse_array(&mut self) -> Result<JsonValue, VerifyError> {
        self.pos += 1;
        let mut arr = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(arr));
        }
        loop {
            arr.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(arr));
                }
                _ => return Err(VerifyError::JsonError("expected ',' or ']'".into())),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, VerifyError> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let k = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(VerifyError::JsonError("expected ':'".into()));
            }
            self.pos += 1;
            let v = self.parse_value()?;
            map.insert(k, v);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(VerifyError::JsonError("expected ',' or '}'".into())),
            }
        }
    }
}

// ============================================================================
// 9. Bit-for-Bit Validators for Repository JSON Vector Suites
// ============================================================================

/// Validates `data/bitcoin_core_p2mr_vectors.json` (positive end-to-end tx/witness vectors
/// and all negative tamper vectors) bit-for-bit.
pub fn verify_bitcoin_core_p2mr_vectors_json(src: &str) -> Result<(usize, usize), VerifyError> {
    let root = parse_json(src)?;
    let pos_vecs = root.get("positive_vectors")?.as_arr()?;
    let neg_vecs = root.get("negative_vectors")?.as_arr()?;

    let mut pos_by_name: BTreeMap<String, &JsonValue> = BTreeMap::new();

    for v in pos_vecs {
        let name = v.get("name")?.as_str()?;
        pos_by_name.insert(name.to_string(), v);

        let spk = hex_decode(v.get("p2mr_script_pubkey_hex")?.as_str()?)?;
        let p2mr_root = hex_decode_32(v.get("p2mr_root_hex")?.as_str()?)?;
        if spk != p2mr_script_pubkey(&p2mr_root) {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: scriptPubKey mismatch"
            )));
        }
        let expected_addr = v.get("p2mr_bech32m_address")?.as_str()?;
        let got_addr = p2mr_bech32m_address(&p2mr_root)?;
        if got_addr != expected_addr {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: bc1z address mismatch ({got_addr} != {expected_addr})"
            )));
        }
        let (hrp, wver, wprog) = decode_bech32m(expected_addr)?;
        if hrp != "bc" || wver != 2 || wprog != p2mr_root {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: bc1z decode mismatch"
            )));
        }

        let tx_obj = v.get("tx")?;
        let tx = P2mrTx {
            version: tx_obj.get("version")?.as_i64()? as i32,
            locktime: tx_obj.get("locktime")?.as_u64()? as u32,
            inputs: vec![TxIn {
                prev_txid_le: hex_decode_32(tx_obj.get("prev_txid_le_hex")?.as_str()?)?,
                prev_vout: tx_obj.get("prev_vout")?.as_u64()? as u32,
                sequence: tx_obj.get("sequence")?.as_u64()? as u32,
                spent_value_sats: tx_obj.get("spent_value_sats")?.as_u64()?,
                spent_script_pubkey: spk.clone(),
            }],
            outputs: tx_obj
                .get("outputs")?
                .as_arr()?
                .iter()
                .map(|o| {
                    Ok(TxOut {
                        value_sats: o.get("value_sats")?.as_u64()?,
                        script_pubkey: hex_decode(o.get("script_pubkey_hex")?.as_str()?)?,
                    })
                })
                .collect::<Result<Vec<_>, VerifyError>>()?,
        };

        let nw_bytes = tx.serialize_non_witness();
        if hex_encode(&nw_bytes) != tx_obj.get("non_witness_tx_hex")?.as_str()? {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: non-witness tx hex mismatch"
            )));
        }
        if nw_bytes.len() as u64 != v.get("non_witness_bytes")?.as_u64()? {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: non_witness_bytes mismatch"
            )));
        }

        let sig = hex_decode(v.get("signature_hex")?.as_str()?)?;
        let leaf_script = hex_decode(v.get("leaf_script_hex")?.as_str()?)?;
        let control_block = hex_decode(v.get("control_block_hex")?.as_str()?)?;

        let leaf_hash = verify_p2mr_control_block(&p2mr_root, &leaf_script, &control_block)?;
        if hex_encode(&leaf_hash) != v.get("tapleaf_hash_hex")?.as_str()? {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: tapleaf_hash_hex mismatch"
            )));
        }

        let sighash = tx.compute_tap_sighash_script_path(0, &leaf_hash, 0x00)?;
        if hex_encode(&sighash) != v.get("tap_sighash_hex")?.as_str()? {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: tap_sighash_hex mismatch"
            )));
        }

        let witness_stack = vec![sig.clone(), leaf_script.clone(), control_block.clone()];
        let matched_profile = verify_p2mr_wotsc_witness(&spk, &witness_stack, &sighash)?;
        if matched_profile != v.get("profile_id")?.as_str()? {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: profile_id mismatch ({matched_profile})"
            )));
        }

        let wit_bytes = serialized_witness_bytes(&witness_stack);
        let (wu, vb) = tx_weight_and_vbytes(nw_bytes.len(), wit_bytes);
        if sig.len() as u64 != v.get("sig_bytes")?.as_u64()?
            || wit_bytes as u64 != v.get("witness_bytes")?.as_u64()?
            || wu as u64 != v.get("weight_wu")?.as_u64()?
            || vb as u64 != v.get("vbytes")?.as_u64()?
        {
            return Err(VerifyError::VectorMismatch(format!(
                "{name}: witness_bytes/WU/vB mismatch (got {wit_bytes}/{wu}/{vb})"
            )));
        }
    }

    for nv in neg_vecs {
        let name = nv.get("name")?.as_str()?;
        let kind = nv.get("kind")?.as_str()?;
        match kind {
            "non_minimal_compact_size" => {
                let raw = hex_decode(nv.get("bytes_hex")?.as_str()?)?;
                if decode_compact_size(&raw).is_ok() {
                    return Err(VerifyError::VectorMismatch(format!(
                        "{name}: non-minimal CompactSize was accepted!"
                    )));
                }
            }
            "invalid_bech32m" => {
                let addr = nv.get("address")?.as_str()?;
                if decode_bech32m(addr).is_ok() {
                    return Err(VerifyError::VectorMismatch(format!(
                        "{name}: invalid Bech32m address was accepted!"
                    )));
                }
            }
            "wrong_tagged_hash" => {
                let wrong_tag = nv.get("wrong_tag")?.as_str()?;
                let leaf_script = hex_decode(nv.get("leaf_script_hex")?.as_str()?)?;
                let expected = hex_decode_32(nv.get("expected_tapleaf_hash_hex")?.as_str()?)?;
                let mut payload = vec![TAPSCRIPT_LEAF_VERSION];
                payload.extend_from_slice(&encode_compact_size(leaf_script.len() as u64));
                payload.extend_from_slice(&leaf_script);
                let bad = tagged_hash(wrong_tag, &payload);
                if bad == expected {
                    return Err(VerifyError::VectorMismatch(format!(
                        "{name}: wrong tag matched TapLeaf!"
                    )));
                }
            }
            "mutated_witness" => {
                let base_name = nv.get("base_vector")?.as_str()?;
                let base = pos_by_name.get(base_name).ok_or_else(|| {
                    VerifyError::VectorMismatch(format!("{name}: unknown base vector {base_name}"))
                })?;
                let spk = hex_decode(base.get("p2mr_script_pubkey_hex")?.as_str()?)?;
                let mut sig = hex_decode(base.get("signature_hex")?.as_str()?)?;
                let mut leaf = hex_decode(base.get("leaf_script_hex")?.as_str()?)?;
                let mut cb = hex_decode(base.get("control_block_hex")?.as_str()?)?;
                let mut sighash = hex_decode_32(base.get("tap_sighash_hex")?.as_str()?)?;

                let target = nv.get("mutate_target")?.as_str()?;
                let byte_idx = nv.get("byte_index")?.as_u64()? as usize;
                let xor_mask = nv.get("xor_mask")?.as_u64()? as u8;
                match target {
                    "signature" => sig[byte_idx] ^= xor_mask,
                    "leaf_script" => leaf[byte_idx] ^= xor_mask,
                    "control_block" => cb[byte_idx] ^= xor_mask,
                    "sighash" => sighash[byte_idx] ^= xor_mask,
                    _ => {
                        return Err(VerifyError::VectorMismatch(format!(
                            "{name}: unknown mutate_target '{target}'"
                        )))
                    }
                }
                let stack = vec![sig, leaf, cb];
                if verify_p2mr_wotsc_witness(&spk, &stack, &sighash).is_ok() {
                    return Err(VerifyError::VectorMismatch(format!(
                        "{name}: tampered witness was accepted!"
                    )));
                }
            }
            "mutated_leaf_recommit" => {
                let base_name = nv.get("base_vector")?.as_str()?;
                let base = pos_by_name.get(base_name).ok_or_else(|| {
                    VerifyError::VectorMismatch(format!("{name}: unknown base vector {base_name}"))
                })?;
                let sig = hex_decode(base.get("signature_hex")?.as_str()?)?;
                let mut leaf = hex_decode(base.get("leaf_script_hex")?.as_str()?)?;
                let cb = hex_decode(base.get("control_block_hex")?.as_str()?)?;
                let new_tag = nv.get("new_profile_tag")?.as_u64()? as u8;
                let expected_err = nv.get("expected_error")?.as_str()?;

                if leaf.len() != 35 || leaf[0] != 0x21 {
                    return Err(VerifyError::VectorMismatch(format!(
                        "{name}: base vector is not a 35-byte tagged leaf script"
                    )));
                }
                leaf[1] = new_tag;
                let new_leaf_hash = tap_leaf_hash(cb[0] & 0xfe, &leaf);
                let mut new_root = new_leaf_hash;
                let depth = (cb.len() - 1) / 32;
                for d in 0..depth {
                    let mut sib = [0u8; 32];
                    sib.copy_from_slice(&cb[1 + 32 * d..1 + 32 * (d + 1)]);
                    new_root = tap_branch_hash(&new_root, &sib);
                }
                let new_spk = p2mr_script_pubkey(&new_root);

                let tx_obj = base.get("tx")?;
                let new_tx = P2mrTx {
                    version: tx_obj.get("version")?.as_i64()? as i32,
                    locktime: tx_obj.get("locktime")?.as_u64()? as u32,
                    inputs: vec![TxIn {
                        prev_txid_le: hex_decode_32(tx_obj.get("prev_txid_le_hex")?.as_str()?)?,
                        prev_vout: tx_obj.get("prev_vout")?.as_u64()? as u32,
                        sequence: tx_obj.get("sequence")?.as_u64()? as u32,
                        spent_value_sats: tx_obj.get("spent_value_sats")?.as_u64()?,
                        spent_script_pubkey: new_spk.to_vec(),
                    }],
                    outputs: tx_obj
                        .get("outputs")?
                        .as_arr()?
                        .iter()
                        .map(|o| {
                            Ok(TxOut {
                                value_sats: o.get("value_sats")?.as_u64()?,
                                script_pubkey: hex_decode(o.get("script_pubkey_hex")?.as_str()?)?,
                            })
                        })
                        .collect::<Result<Vec<_>, VerifyError>>()?,
                };
                let new_sighash = new_tx.compute_tap_sighash_script_path(0, &new_leaf_hash, 0x00)?;
                let stack = vec![sig, leaf, cb];
                let res = verify_p2mr_wotsc_witness(&new_spk, &stack, &new_sighash);
                match (expected_err, res) {
                    ("pubkey_invalid", Err(VerifyError::InvalidLeafScript)) => {}
                    ("sig_invalid", Err(_)) => {}
                    (_, Ok(p)) => {
                        return Err(VerifyError::VectorMismatch(format!(
                            "{name}: mutated leaf recommit was accepted as {p}!"
                        )));
                    }
                    (exp, Err(e)) => {
                        return Err(VerifyError::VectorMismatch(format!(
                            "{name}: expected {exp} rejection, got {e}"
                        )));
                    }
                }
            }
            other => {
                return Err(VerifyError::VectorMismatch(format!(
                    "{name}: unknown negative vector kind '{other}'"
                )))
            }
        }
    }

    Ok((pos_vecs.len(), neg_vecs.len()))
}

/// Validates `data/p2mr_test_vectors.json` (CAVP, BIP-350, BIP-341/360 interop, and 5 live exact-XOF vectors).
pub fn verify_p2mr_test_vectors_json(src: &str) -> Result<(usize, usize, usize, usize), VerifyError> {
    let root = parse_json(src)?;

    let cavp = root.get("fips180_4_cavp_vectors")?.as_arr()?;
    for c in cavp {
        let name = c.get("name")?.as_str()?;
        let msg = c.get("message")?.as_str()?;
        let rep = c.get("repeat")?.as_u64()? as usize;
        let exp = c.get("sha256_hex")?.as_str()?;
        let mut h = Sha256::new();
        for _ in 0..rep {
            h.update(msg.as_bytes());
        }
        let got = hex_encode(&h.finalize());
        if got != exp {
            return Err(VerifyError::VectorMismatch(format!("CAVP {name} mismatch")));
        }
    }

    let b350 = root.get("bip350_bech32m_vectors")?.as_arr()?;
    for b in b350 {
        let name = b.get("name")?.as_str()?;
        let hrp = b.get("hrp")?.as_str()?;
        let witver = b.get("witver")?.as_u64()? as u8;
        let prog = hex_decode(b.get("witprog_hex")?.as_str()?)?;
        let exp = b.get("address")?.as_str()?;
        let got = encode_bech32m(hrp, witver, &prog)?;
        if got != exp {
            return Err(VerifyError::VectorMismatch(format!("BIP-350 {name} mismatch")));
        }
        let (d_hrp, d_ver, d_prog) = decode_bech32m(exp)?;
        if d_hrp != hrp || d_ver != witver || d_prog != prog {
            return Err(VerifyError::VectorMismatch(format!(
                "BIP-350 {name} decode mismatch"
            )));
        }
    }

    let iop = root.get("bip341_bip360_interop_vectors")?.as_arr()?;
    for iv in iop {
        let name = iv.get("name")?.as_str()?;
        let lv = iv.get("leaf_version")?.as_u64()? as u8;
        let l0 = hex_decode(iv.get("leaf0_script_hex")?.as_str()?)?;
        let cs_exp = iv.get("compact_size_hex")?.as_str()?;
        if hex_encode(&encode_compact_size(l0.len() as u64)) != cs_exp {
            return Err(VerifyError::VectorMismatch(format!("{name}: CompactSize")));
        }
        let h0 = tap_leaf_hash(lv, &l0);
        let sib = hex_decode_32(iv.get("sibling_hash_hex")?.as_str()?)?;
        let r = tap_branch_hash(&h0, &sib);
        if hex_encode(&h0) != iv.get("leaf0_hash_hex")?.as_str()?
            || hex_encode(&r) != iv.get("p2mr_root_hex")?.as_str()?
            || hex_encode(&p2mr_script_pubkey(&r)) != iv.get("p2mr_script_pubkey_hex")?.as_str()?
            || p2mr_bech32m_address(&r)? != iv.get("p2mr_bech32m_address")?.as_str()?
        {
            return Err(VerifyError::VectorMismatch(format!("{name}: P2MR interop")));
        }
    }

    let signed = root.get("p2mr_signed_vectors")?.as_arr()?;
    for sv in signed {
        let name = sv.get("name")?.as_str()?;
        let n_bytes = sv.get("n_bytes")?.as_u64()? as usize;
        let radices: Vec<u32> = sv
            .get("radices")?
            .as_arr()?
            .iter()
            .map(|x| Ok(x.as_u64()? as u32))
            .collect::<Result<_, VerifyError>>()?;
        let b_z = sv.get("b_z")?.as_u64()? as usize;
        let target_sum = sv.get("target_sum")?.as_u64()? as u32;
        let pk_seed = hex_decode(sv.get("pk_seed_hex")?.as_str()?)?;
        let pk_root = hex_decode(sv.get("pk_root_hex")?.as_str()?)?;
        let sighash = hex_decode(sv.get("sighash_hex")?.as_str()?)?;
        let ctr = sv.get("ctr")?.as_u64()? as u32;
        let chains: Vec<Vec<u8>> = sv
            .get("chains_hex")?
            .as_arr()?
            .iter()
            .map(|x| hex_decode(x.as_str()?))
            .collect::<Result<_, VerifyError>>()?;
        let digits = wotsc_verify_raw(
            &radices,
            b_z,
            target_sum,
            n_bytes,
            &pk_seed,
            &pk_root,
            &sighash,
            ctr,
            &chains,
        )?;
        let exp_digits: Vec<u32> = sv
            .get("digits")?
            .as_arr()?
            .iter()
            .map(|x| Ok(x.as_u64()? as u32))
            .collect::<Result<_, VerifyError>>()?;
        if digits != exp_digits {
            return Err(VerifyError::VectorMismatch(format!("{name}: digits mismatch")));
        }
        let leaf0 = hex_decode(sv.get("leaf0_script_hex")?.as_str()?)?;
        let cb = hex_decode(sv.get("control_block_hex")?.as_str()?)?;
        let p2mr_root = hex_decode_32(sv.get("p2mr_root_hex")?.as_str()?)?;
        verify_p2mr_control_block(&p2mr_root, &leaf0, &cb)?;
        if p2mr_bech32m_address(&p2mr_root)? != sv.get("p2mr_bech32m_address")?.as_str()? {
            return Err(VerifyError::VectorMismatch(format!("{name}: bc1z mismatch")));
        }
    }

    Ok((cavp.len(), b350.len(), iop.len(), signed.len()))
}

/// Validates `data/bip360_economics.json` integer weight / vbytes / throughput rows.
pub fn verify_bip360_economics_json(src: &str) -> Result<usize, VerifyError> {
    let root = parse_json(src)?;
    let schemes = root.get("schemes")?.as_arr()?;
    for s in schemes {
        let label = s.get("label")?.as_str()?;
        let qsafe = s.get("quantum_safe")?.as_bool()?;
        let sig_b = s.get("sig_bytes")?.as_u64()? as usize;
        let pk_b = s.get("pk_bytes")?.as_u64()? as usize;
        let wu0_exp = s.get("weight_wu_m0")?.as_u64()? as usize;
        let vb0_exp = s.get("vbytes_m0")?.as_u64()? as usize;
        let tx0_exp = s.get("tx_per_block_m0")?.as_u64()? as usize;
        let wu1_exp = s.get("weight_wu_m1")?.as_u64()? as usize;
        let vb1_exp = s.get("vbytes_m1")?.as_u64()? as usize;
        let tx1_exp = s.get("tx_per_block_m1")?.as_u64()? as usize;

        let wu0 = if qsafe { p2mr_model_weight_wu(sig_b, pk_b, 0) } else { 616 };
        let wu1 = if qsafe { p2mr_model_weight_wu(sig_b, pk_b, 1) } else { 616 };
        if wu0 != wu0_exp
            || (wu0 + 3) / 4 != vb0_exp
            || 4_000_000 / wu0 != tx0_exp
            || wu1 != wu1_exp
            || (wu1 + 3) / 4 != vb1_exp
            || 4_000_000 / wu1 != tx1_exp
        {
            return Err(VerifyError::VectorMismatch(format!(
                "BIP-360 economics mismatch on '{label}'"
            )));
        }
    }
    Ok(schemes.len())
}

// ============================================================================
// 10. Comprehensive Unit & Negative Tamper Test Suite
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sha256_cavp_vectors() {
        assert_eq!(
            hex_encode(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex_encode(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex_encode(&sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        let mut h = Sha256::new();
        let chunk = [b'a'; 1000];
        for _ in 0..1000 {
            h.update(&chunk);
        }
        assert_eq!(
            hex_encode(&h.finalize()),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    #[test]
    fn test_compact_size_canonical_and_non_minimal_rejection() {
        let cases: &[(u64, &[u8])] = &[
            (0, &[0x00]),
            (252, &[0xfc]),
            (253, &[0xfd, 0xfd, 0x00]),
            (260, &[0xfd, 0x04, 0x01]),
            (0xffff, &[0xfd, 0xff, 0xff]),
            (0x1_0000, &[0xfe, 0x00, 0x00, 0x01, 0x00]),
            (0xffff_ffff, &[0xfe, 0xff, 0xff, 0xff, 0xff]),
            (0x1_0000_0000, &[0xff, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]),
        ];
        for &(v, expected) in cases {
            let enc = encode_compact_size(v);
            assert_eq!(enc.as_slice(), expected);
            let (dec, consumed) = decode_compact_size(&enc).expect("canonical decode");
            assert_eq!(dec, v);
            assert_eq!(consumed, expected.len());
        }
        // Negative: non-minimal encodings MUST be rejected
        assert_eq!(
            decode_compact_size(&[0xfd, 0xfc, 0x00]),
            Err(VerifyError::CompactSizeNonMinimal)
        );
        assert_eq!(
            decode_compact_size(&[0xfe, 0xff, 0xff, 0x00, 0x00]),
            Err(VerifyError::CompactSizeNonMinimal)
        );
        assert_eq!(
            decode_compact_size(&[0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00]),
            Err(VerifyError::CompactSizeNonMinimal)
        );
        assert_eq!(
            decode_compact_size(&[0xfd, 0x00]),
            Err(VerifyError::CompactSizeTruncated)
        );
    }

    #[test]
    fn test_bech32m_bip350_and_negative_tamper() {
        let g = hex_decode("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798").unwrap();
        let addr_v1 = encode_bech32m("bc", 1, &g).unwrap();
        assert_eq!(
            addr_v1,
            "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0"
        );
        let v2_16 = hex_decode("751e76e8199196d454941c45d1b3a323").unwrap();
        let addr_v2 = encode_bech32m("bc", 2, &v2_16).unwrap();
        assert_eq!(addr_v2, "bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs");
        let (hrp, ver, prog) = decode_bech32m(&addr_v2).unwrap();
        assert_eq!((hrp.as_str(), ver, prog), ("bc", 2, v2_16));

        // Negative: invalid checksum, mixed case, witness v0
        assert!(decode_bech32m("bc1zw508d6qejxtdg4y5r3zarvaryvaxxpct").is_err());
        assert!(decode_bech32m("Bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs").is_err());
        assert!(decode_bech32m("bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4").is_err());
    }

    #[test]
    fn test_flagship_wotsc_profiles_sign_verify_and_tamper() {
        let sk_seed = [0x11u8; 16];
        let pk_seed = [0x22u8; 16];
        let msg = sha256(b"Bitcoin BIP-360 P2MR WOTS+C Reference Test Message");

        for profile in [&PROFILE_WOTSC_211B, &PROFILE_WOTSC_243B, &PROFILE_WOTSC_196B] {
            let pk_root_vec = wotsc_keygen(profile.radices, 16, &sk_seed, &pk_seed);
            let mut pk_root = [0u8; 16];
            pk_root.copy_from_slice(&pk_root_vec);

            let (sig, ctr, digits) = wotsc_sign_wire(profile, &sk_seed, &pk_seed, &msg).unwrap();
            assert_eq!(sig.len(), profile.sig_bytes());
            assert_eq!(digits.iter().sum::<u32>(), profile.target_sum);

            // Valid verification passes
            let got_digits = wotsc_verify_wire(profile, &pk_seed, &pk_root, &msg, &sig).unwrap();
            assert_eq!(got_digits, digits);

            // Negative 1: mutated chain byte (forged chain extension / step tamper)
            let mut bad_chain = sig.clone();
            bad_chain[profile.ctr_bytes] ^= 0x01;
            assert!(wotsc_verify_wire(profile, &pk_seed, &pk_root, &msg, &bad_chain).is_err());

            // Negative 2: mutated counter (wrong sum / XOF rejection)
            let mut bad_ctr_sig = sig.clone();
            let bad_ctr = (ctr + 1).to_be_bytes();
            bad_ctr_sig[..profile.ctr_bytes].copy_from_slice(&bad_ctr[4 - profile.ctr_bytes..4]);
            assert!(wotsc_verify_wire(profile, &pk_seed, &pk_root, &msg, &bad_ctr_sig).is_err());

            // Negative 3: mutated sighash
            let mut bad_msg = msg;
            bad_msg[0] ^= 0x80;
            assert!(wotsc_verify_wire(profile, &pk_seed, &pk_root, &bad_msg, &sig).is_err());
        }
    }

    #[test]
    fn test_xmss_wotsc_q256_325b_and_p2mr_witness() {
        let master_sk = [0x33u8; 16];
        let pk_seed = [0x44u8; 16];
        let msg = sha256(b"Bitcoin BIP-360 P2MR XMSS-WOTS+C q=256 Test");

        // Build full 8-level (256-leaf) XMSS-WOTS+C tree deterministically (~0.2s in --release)
        // Wait: for debug builds (`cargo test`), verify via leaf 0 + deterministic sibling path
        // so both debug and release tests stay instant while exercising exact 325-byte wire logic!
        let leaf_idx: u8 = 7;
        let leaf_sk = xmss_leaf_sk_seed(&master_sk, &pk_seed, leaf_idx as u32);
        let wots_root_vec = wotsc_keygen(PROFILE_WOTSC_196B.radices, 16, &leaf_sk, &pk_seed);
        let mut wots_root = [0u8; 16];
        wots_root.copy_from_slice(&wots_root_vec);

        let mut auth_path = [[0u8; 16]; XMSS_Q256_HEIGHT];
        for (l, node) in auth_path.iter_mut().enumerate() {
            let d = sha256(&[b'X', b'S', l as u8]);
            node.copy_from_slice(&d[..16]);
        }
        let pk_root = xmss_fold_auth_path(&pk_seed, leaf_idx as u32, &wots_root, &auth_path);

        let (wots_sig, _, _) = wotsc_sign_wire(&PROFILE_WOTSC_196B, &leaf_sk, &pk_seed, &msg).unwrap();
        let mut xmss_sig = Vec::with_capacity(XMSS_Q256_SIG_BYTES);
        xmss_sig.push(leaf_idx);
        xmss_sig.extend_from_slice(&wots_sig);
        for node in &auth_path {
            xmss_sig.extend_from_slice(node);
        }
        assert_eq!(xmss_sig.len(), 325);

        // Wrap inside a 2-leaf BIP-360 P2MR script tree and verify full witness
        let leaf_script = build_wotsc_leaf_script(&pk_seed, &pk_root);
        let leaf_hash = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &leaf_script);
        let sib_leaf = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &[0x02, 0x90, 0x01, 0xb2, 0x75, 0x51]);
        let p2mr_root = tap_branch_hash(&leaf_hash, &sib_leaf);
        let spk = p2mr_script_pubkey(&p2mr_root);
        let mut cb = vec![P2MR_TAPSCRIPT_CONTROL_BYTE];
        cb.extend_from_slice(&sib_leaf);

        let witness = vec![xmss_sig.clone(), leaf_script.to_vec(), cb.clone()];
        assert_eq!(
            verify_p2mr_wotsc_witness(&spk, &witness, &msg).unwrap(),
            "xmss_wotsc_128_q256_325B"
        );
        assert_eq!(serialized_witness_bytes(&witness), 400);
        assert_eq!(tx_weight_and_vbytes(137, 400), (948, 237));

        // Negative: tampered XMSS auth path node MUST fail
        let mut bad_sig = xmss_sig.clone();
        bad_sig[300] ^= 0x01;
        assert!(verify_p2mr_wotsc_witness(&spk, &[bad_sig, leaf_script.to_vec(), cb.clone()], &msg).is_err());

        // Negative: wrong BIP-360 tag does NOT match TapLeaf
        let mut bad_payload = vec![TAPSCRIPT_LEAF_VERSION];
        bad_payload.extend_from_slice(&encode_compact_size(leaf_script.len() as u64));
        bad_payload.extend_from_slice(&leaf_script);
        assert_ne!(tagged_hash("WrongLeafTag", &bad_payload), leaf_hash);

        // Negative: tampered P2MR Merkle sibling MUST fail
        let mut bad_cb = cb;
        bad_cb[5] ^= 0x40;
        assert!(verify_p2mr_wotsc_witness(&spk, &[xmss_sig, leaf_script.to_vec(), bad_cb], &msg).is_err());
    }

    #[test]
    fn test_forged_chain_extension_and_xmss_full_tree() {
        let sk_seed = [0x55u8; 16];
        let pk_seed = [0x66u8; 16];
        let msg = sha256(b"Forged Chain Extension Test");
        let pk_root_vec = wotsc_keygen(PROFILE_WOTSC_211B.radices, 16, &sk_seed, &pk_seed);
        let mut pk_root = [0u8; 16];
        pk_root.copy_from_slice(&pk_root_vec);
        let (sig, ctr, digits) = wotsc_sign_wire(&PROFILE_WOTSC_211B, &sk_seed, &pk_seed, &msg).unwrap();

        // Attempt chain-extension forgery: advance chain 0 by one step using chain_step
        let (_, mut chains) = decode_wotsc_sig(&PROFILE_WOTSC_211B, &sig).unwrap();
        let d0 = digits[0];
        chains[0] = chain_step(&pk_seed, 0, d0 as u16, 16, &chains[0]);
        let forged_sig = encode_wotsc_sig(&PROFILE_WOTSC_211B, ctr, &chains);
        assert_eq!(
            wotsc_verify_wire(&PROFILE_WOTSC_211B, &pk_seed, &pk_root, &msg, &forged_sig),
            Err(VerifyError::PublicKeyMismatch)
        );

        // Wrong sum constraint MUST fail XOF decoder
        assert!(decode_wotsc_digest_xof(
            PROFILE_WOTSC_211B.radices,
            PROFILE_WOTSC_211B.b_z,
            PROFILE_WOTSC_211B.target_sum + 1,
            &pk_seed,
            &msg,
            ctr,
        )
        .is_none());

        // Full 4-leaf (h=2) XMSS keygen roundtrip check
        let (root_h2, leaves_h2) = xmss_keygen(2, &sk_seed, &pk_seed);
        assert_eq!(leaves_h2.len(), 4);
        let l0_sk = xmss_leaf_sk_seed(&sk_seed, &pk_seed, 0);
        let l0_wots = wotsc_keygen(PROFILE_WOTSC_196B.radices, 16, &l0_sk, &pk_seed);
        let mut l0_wr = [0u8; 16];
        l0_wr.copy_from_slice(&l0_wots);
        let n1_right = xmss_node_hash(&pk_seed, 1, 1, &leaves_h2[2], &leaves_h2[3]);
        assert_eq!(xmss_fold_auth_path(&pk_seed, 0, &l0_wr, &[leaves_h2[1], n1_right]), root_h2);
    }

    #[test]
    fn test_v150_fast_verify_and_stars_and_bars_profiles() {
        // Exact metadata parity with bitcoin-p2mr-wotsc/src/script/wotsc.cpp
        assert_eq!(PROFILE_WOTSC_259B_FAST.xof_bits(), 128);
        assert_eq!(PROFILE_WOTSC_259B_FAST.sig_bytes(), 259);
        assert_eq!(PROFILE_WOTSC_259B_FAST.max_sum(), 4080);
        assert_eq!(PROFILE_WOTSC_259B_FAST.verif_sha256_ops(), 1493);

        assert_eq!(PROFILE_WOTSC_196B_OPT.xof_bits(), 129);
        assert_eq!(PROFILE_WOTSC_196B_OPT.sig_bytes(), 196);
        assert_eq!(PROFILE_WOTSC_196B_OPT.max_sum(), 19494);
        assert_eq!(PROFILE_WOTSC_196B_OPT.verif_sha256_ops(), 4463);

        assert_eq!(PROFILE_WOTSC_243B_FAST.xof_bits(), 129);
        assert_eq!(PROFILE_WOTSC_243B_FAST.sig_bytes(), 243);
        assert_eq!(PROFILE_WOTSC_243B_FAST.max_sum(), 5543);
        assert_eq!(PROFILE_WOTSC_243B_FAST.verif_sha256_ops(), 1592);

        assert_eq!(PROFILE_WOTSC_258B_G10.xof_bits(), 128);
        assert_eq!(PROFILE_WOTSC_258B_G10.sig_bytes(), 258);
        assert_eq!(PROFILE_WOTSC_258B_G10.max_sum(), 4080);
        assert_eq!(PROFILE_WOTSC_258B_G10.verif_sha256_ops(), 1804);

        let sk_seed = [0x77u8; 16];
        let pk_seed = [0x88u8; 16];
        let msg = sha256(b"Bitcoin BIP-360 v1.5.0 Fast-Verify & Near-Optimal Profiles");

        for profile in [
            &PROFILE_WOTSC_259B_FAST,
            &PROFILE_WOTSC_258B_G10,
            &PROFILE_WOTSC_243B_FAST,
            &PROFILE_WOTSC_196B_OPT,
        ] {
            let pk_root_vec = wotsc_keygen(profile.radices, 16, &sk_seed, &pk_seed);
            let mut pk_root = [0u8; 16];
            pk_root.copy_from_slice(&pk_root_vec);

            let (sig, ctr, digits) = wotsc_sign_wire(profile, &sk_seed, &pk_seed, &msg).unwrap();
            assert_eq!(sig.len(), profile.sig_bytes());
            assert_eq!(digits.iter().sum::<u32>(), profile.target_sum);

            // Wrap in single-leaf P2MR witness and verify
            let leaf_script = build_wotsc_leaf_script(&pk_seed, &pk_root);
            let leaf_hash = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &leaf_script);
            let spk = p2mr_script_pubkey(&leaf_hash);
            let cb = vec![P2MR_TAPSCRIPT_CONTROL_BYTE];
            let witness = vec![sig.clone(), leaf_script.to_vec(), cb.clone()];

            if profile.sig_bytes() == 259 {
                assert_eq!(
                    verify_p2mr_wotsc_witness(&spk, &witness, &msg).unwrap(),
                    PROFILE_WOTSC_259B_FAST.id
                );
                assert_eq!(tx_weight_and_vbytes(137, serialized_witness_bytes(&witness)), (850, 213));
            }
            assert_eq!(
                verify_p2mr_wotsc_witness_profile(profile, &spk, &witness, &msg).unwrap(),
                profile.id
            );

            // Negative tamper: mutated chain byte and mutated counter must both fail
            let mut bad_sig = sig.clone();
            bad_sig[profile.ctr_bytes] ^= 0x01;
            assert!(verify_p2mr_wotsc_witness_profile(
                profile,
                &spk,
                &[bad_sig, leaf_script.to_vec(), cb.clone()],
                &msg
            )
            .is_err());

            let mut bad_ctr = sig;
            let next_ctr = (ctr + 1).to_be_bytes();
            bad_ctr[..profile.ctr_bytes].copy_from_slice(&next_ctr[4 - profile.ctr_bytes..4]);
            assert!(verify_p2mr_wotsc_witness_profile(
                profile,
                &spk,
                &[bad_ctr, leaf_script.to_vec(), cb],
                &msg
            )
            .is_err());
        }
    }

    #[test]
    fn test_tagged_33b_pubkeys_all_8_profiles_and_sighash_suffix() {
        let sk_seed = [0x91u8; 16];
        let pk_seed = [0x92u8; 16];
        let msg = sha256(b"Bitcoin BIP-360 Tagged 33B PubKey Interop Test All 8 Profiles");

        // 1. All 7 WOTS+C profiles (0x01, 0x02, 0x03, 0x05, 0x06, 0x07, 0x08) via 35B tagged leaf script
        let wots_profiles = [
            &PROFILE_WOTSC_196B,
            &PROFILE_WOTSC_211B,
            &PROFILE_WOTSC_243B,
            &PROFILE_WOTSC_196B_OPT,
            &PROFILE_WOTSC_243B_FAST,
            &PROFILE_WOTSC_258B_G10,
            &PROFILE_WOTSC_259B_FAST,
        ];
        for profile in wots_profiles {
            let pk_root_vec = wotsc_keygen(profile.radices, 16, &sk_seed, &pk_seed);
            let mut pk_root = [0u8; 16];
            pk_root.copy_from_slice(&pk_root_vec);
            let (sig, _, _) = wotsc_sign_wire(profile, &sk_seed, &pk_seed, &msg).unwrap();

            let leaf = build_wotsc_tagged_leaf_script(profile.tag, &pk_seed, &pk_root).unwrap();
            assert_eq!(leaf.len(), 35);
            let lh = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &leaf);
            let spk = p2mr_script_pubkey(&lh);
            let cb = vec![P2MR_TAPSCRIPT_CONTROL_BYTE];

            // Default (implicit SIGHASH_DEFAULT 0x00) succeeds and returns exact profile.id
            assert_eq!(
                verify_p2mr_wotsc_witness(&spk, &[sig.clone(), leaf.to_vec(), cb.clone()], &msg).unwrap(),
                profile.id
            );
            assert_eq!(
                verify_p2mr_wotsc_witness_profile(profile, &spk, &[sig.clone(), leaf.to_vec(), cb.clone()], &msg).unwrap(),
                profile.id
            );

            // Explicit SIGHASH_ALL (0x01) suffix succeeds
            let mut sig_all = sig.clone();
            sig_all.push(0x01);
            assert_eq!(
                verify_p2mr_wotsc_witness(&spk, &[sig_all, leaf.to_vec(), cb.clone()], &msg).unwrap(),
                profile.id
            );

            // Negative: explicit SIGHASH_DEFAULT (0x00) suffix MUST fail with InvalidSighashType(0x00)
            let mut sig_bad_ht0 = sig.clone();
            sig_bad_ht0.push(0x00);
            assert_eq!(
                verify_p2mr_wotsc_witness(&spk, &[sig_bad_ht0, leaf.to_vec(), cb.clone()], &msg),
                Err(VerifyError::InvalidSighashType(0x00))
            );

            // Negative: undefined sighash suffix (0x04) MUST fail
            let mut sig_bad_ht4 = sig.clone();
            sig_bad_ht4.push(0x04);
            assert_eq!(
                verify_p2mr_wotsc_witness(&spk, &[sig_bad_ht4, leaf.to_vec(), cb.clone()], &msg),
                Err(VerifyError::InvalidSighashType(0x04))
            );

            // Negative: zero P2MR control-block parity bit (0xc0) MUST fail per BIP-360 v0.13.0
            assert_eq!(
                verify_p2mr_wotsc_witness(&spk, &[sig.clone(), leaf.to_vec(), vec![0xc0]], &msg),
                Err(VerifyError::InvalidControlBlock)
            );

            // Negative: unknown tag (0x00, 0x09, 0xff) MUST fail with InvalidLeafScript
            for bad_tag in [0x00u8, 0x09u8, 0xffu8] {
                let mut bad_leaf = leaf;
                bad_leaf[1] = bad_tag;
                let bad_lh = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &bad_leaf);
                let bad_spk = p2mr_script_pubkey(&bad_lh);
                assert_eq!(
                    verify_p2mr_wotsc_witness(&bad_spk, &[sig.clone(), bad_leaf.to_vec(), cb.clone()], &msg),
                    Err(VerifyError::InvalidLeafScript)
                );
            }
        }

        // 2. Profile 0x04 (stateful XMSS-WOTS+C 325 B) via 35B tagged leaf script
        let leaf_idx: u8 = 5;
        let leaf_sk = xmss_leaf_sk_seed(&sk_seed, &pk_seed, leaf_idx as u32);
        let wr_vec = wotsc_keygen(PROFILE_WOTSC_196B.radices, 16, &leaf_sk, &pk_seed);
        let mut wr = [0u8; 16];
        wr.copy_from_slice(&wr_vec);
        let mut auth_path = [[0u8; 16]; XMSS_Q256_HEIGHT];
        for (l, node) in auth_path.iter_mut().enumerate() {
            let d = sha256(&[b'T', b'X', l as u8]);
            node.copy_from_slice(&d[..16]);
        }
        let xmss_root = xmss_fold_auth_path(&pk_seed, leaf_idx as u32, &wr, &auth_path);
        let (wots_sig, _, _) = wotsc_sign_wire(&PROFILE_WOTSC_196B, &leaf_sk, &pk_seed, &msg).unwrap();
        let mut xmss_sig = Vec::with_capacity(XMSS_Q256_SIG_BYTES);
        xmss_sig.push(leaf_idx);
        xmss_sig.extend_from_slice(&wots_sig);
        for node in &auth_path {
            xmss_sig.extend_from_slice(node);
        }
        let xmss_leaf = build_wotsc_tagged_leaf_script(PROFILE_TAG_XMSS_325B, &pk_seed, &xmss_root).unwrap();
        let xmss_lh = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &xmss_leaf);
        let xmss_spk = p2mr_script_pubkey(&xmss_lh);
        let cb = vec![P2MR_TAPSCRIPT_CONTROL_BYTE];
        assert_eq!(
            verify_p2mr_wotsc_witness(&xmss_spk, &[xmss_sig.clone(), xmss_leaf.to_vec(), cb.clone()], &msg).unwrap(),
            "xmss_wotsc_128_q256_325B"
        );

        // 3. Cross-tag mismatch: 0x05 (196 B opt) signature verified under 0x01 (196 B) tag MUST fail
        let pk05_vec = wotsc_keygen(PROFILE_WOTSC_196B_OPT.radices, 16, &sk_seed, &pk_seed);
        let mut pk05 = [0u8; 16];
        pk05.copy_from_slice(&pk05_vec);
        let (sig05, _, _) = wotsc_sign_wire(&PROFILE_WOTSC_196B_OPT, &sk_seed, &pk_seed, &msg).unwrap();
        let wrong_leaf = build_wotsc_tagged_leaf_script(PROFILE_TAG_196B, &pk_seed, &pk05).unwrap();
        let wrong_lh = tap_leaf_hash(TAPSCRIPT_LEAF_VERSION, &wrong_leaf);
        let wrong_spk = p2mr_script_pubkey(&wrong_lh);
        assert!(verify_p2mr_wotsc_witness(&wrong_spk, &[sig05, wrong_leaf.to_vec(), cb], &msg).is_err());

        // 4. Official bitcoin/bips BIP-360 v0.13.0 p2mr_construction.json test vectors (0xc1 & 0xfb)
        let s_single = hex_decode("20b617298552a72ade070667e86ca63b8f5789a9fe8731ef91202a91c9f3459007ac").unwrap();
        let r_single_v = hex_decode("c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b").unwrap();
        let mut r_single = [0u8; 32];
        r_single.copy_from_slice(&r_single_v);
        assert!(verify_p2mr_control_block(&r_single, &s_single, &[0xc1]).is_ok());
        assert!(verify_p2mr_control_block(&r_single, &s_single, &[0xc0]).is_err());
        assert_eq!(
            encode_bech32m("bc", 2, &r_single).unwrap(),
            "bc1zc5jhzjnlf8pg4mdmhfuvqpvnr2quyd9j7mye5uly6psg9twghu4ssr0v9k"
        );

        let s_dv0 = hex_decode("20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d48ac").unwrap();
        let s_dv1 = hex_decode("06424950333431").unwrap();
        let cb_dv0 = hex_decode("c1f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a").unwrap();
        let cb_dv1 = hex_decode("fb8ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7").unwrap();
        let r_dv_v = hex_decode("6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef").unwrap();
        let mut r_dv = [0u8; 32];
        r_dv.copy_from_slice(&r_dv_v);
        assert!(verify_p2mr_control_block(&r_dv, &s_dv0, &cb_dv0).is_ok());
        assert!(verify_p2mr_control_block(&r_dv, &s_dv1, &cb_dv1).is_ok());
        let mut bad_cb_dv1 = cb_dv1;
        bad_cb_dv1[0] = 0xfa;
        assert!(verify_p2mr_control_block(&r_dv, &s_dv1, &bad_cb_dv1).is_err());
        assert_eq!(
            encode_bech32m("bc", 2, &r_dv).unwrap(),
            "bc1zdskuzp4ts94h87ws0c7drmev3sf9dagewj8qsylyahfyqhf800hsam4d6e"
        );
    }
}
