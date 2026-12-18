```text
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Post-Quantum Hybrid-Radix WOTS+C and XMSS-WOTS+C Signatures over BIP-360 P2MR
  Author: Ivan Bešević <b.ivan.fr@gmail.com> (Independent Researcher, ORCID: 0009-0004-4124-1465)
  Status: Draft
  Type: Standards Track
  Created: 2026-12-18
  License: MIT
```

## Abstract

This document specifies `OP_CHECKSIG_WOTSC` (`0xbc`, redefining Tapscript `OP_SUCCESS188`), a post-quantum hash-based signature verification opcode operating inside Bitcoin BIP-360 Pay-to-Merkle-Root (`P2MR`, witness version 2, `bc1z`) script-path spends. Relying exclusively on FIPS 180-4 `SHA-256`, it defines four fixed-length, machine-certified signature profiles—all strictly below Tapscript's existing 520-byte `MAX_SCRIPT_ELEMENT_SIZE` limit: three single-use mixed-radix `WOTS+C` profiles (`196 B`, `211 B`, and `243 B` strict antichain) and one stateful 256-leaf `XMSS-WOTS+C` profile (`325 B`), each authenticated by a 32-byte public-key commitment (`16 B pk_seed || 16 B pk_root`). All mathematical invariants, exact counter-mode XOF bijection, and QROM/ROM security bounds are formally certified in pure-kernel Lean 4.37.0 and cross-verified across zero-dependency Rust (`rust_verifier/`), strict C99 (`c99/`), Julia (`julia/`), and zero-float Python (`python/`).

## Motivation

BIP-360 `P2MR` removes Taproot's exposed key-path public key by committing outputs solely to a 32-byte Merkle root (`OP_2 <32B root>`), eliminating long-exposure quantum key harvesting. However, BIP-360 itself defines no post-quantum signature opcode, and revealing a public key inside a `P2MR` witness leaf script penalizes lattice schemes (`ML-DSA-44`: `1,312 B` PK + `2,420 B` sig; `FALCON-512`: `897 B` PK + `666 B` sig) relative to 32-byte hash-based keys.

Pure-`SHA-256` hash-based signatures require no new algebraic hardness assumptions, no floating-point Gaussian sampling, and reuse Bitcoin's existing consensus hash primitive. By pairing exact counter-mode `SHA-256` XOF digest decoding with power-of-two hybrid radices and asymmetric fixed-sum slices, `WOTS+C` (`196 B`–`243 B`) and stateful `XMSS-WOTS+C` (`325 B`, `q = 256`) achieve 197–237 vB for standard 1-in, 2-out `P2MR` transactions while remaining under Tapscript's 520-byte stack element limit.

## Specification

### 1. Integration with BIP-360 P2MR

This proposal builds directly on BIP-341, BIP-342, BIP-350, and draft BIP-360 (`P2MR`):

- **Output `scriptPubKey`:** `OP_2 (0x52) || PUSH32 (0x20) || merkle_root (32 B)` (34 bytes).
- **Address encoding:** BIP-350 Bech32m with witness version `2` (`bc1z...` on mainnet).
- **Leaf hash:** `TapLeaf(v, script) = TaggedHash("TapLeaf", v || CompactSize(len(script)) || script)`, using canonical Bitcoin `CompactSize` (non-minimal encodings are invalid).
- **Branch hash:** `TapBranch(a, b) = TaggedHash("TapBranch", min(a, b) || max(a, b))`, with bytewise lexicographic ordering.
- **Witness stack:** `[sig, leaf_script, control_block]` (after optional BIP-341 annex stripping), where `control_block = (leaf_version | 0x00) || sib_0 || ... || sib_{m-1}` has length `1 + 32 * m` (`0 <= m <= 128`, no 32-byte internal key).

### 2. Tapscript Leaf Version and `OP_CHECKSIG_WOTSC` (`0xbc`)

- **Leaf version:** Standard Tapscript `0xc0` (all four profiles below are `<= 325 B <= 520 B`, requiring no change to `MAX_SCRIPT_ELEMENT_SIZE`). Future stateless `BTC-SLH-DSA-C` profiles (`> 520 B`) are deferred to a separate leaf version (e.g., `0xc2`) that lifts the 520-byte element limit.
- **Opcode:** `0xbc` (previously `OP_SUCCESS188` in BIP-342 Tapscript `0xc0`) is redefined as `OP_CHECKSIG_WOTSC`.
- **Canonical leaf script (34 bytes):**
  ```text
  PUSH32 (0x20) || pk_seed (16 B) || pk_root (16 B) || OP_CHECKSIG_WOTSC (0xbc)
  ```
- **Stack semantics:** `OP_CHECKSIG_WOTSC` pops `pubkey` (top of stack) and `sig` (second item):
  1. If `sig` is empty (`0 B`), push `0x00` (empty byte vector, standard Tapscript failed-checksig behavior) and continue.
  2. Fail script execution if `len(pubkey) != 32`. Split `pk_seed = pubkey[0..16]`, `pk_root = pubkey[16..32]`.
  3. Determine `(profile, hash_type, raw_sig)`:
     - If `len(sig) ∈ {196, 211, 243, 325}`: `hash_type = 0x00` (`SIGHASH_DEFAULT`), `raw_sig = sig`.
     - Else if `len(sig) ∈ {197, 212, 244, 326}`: `hash_type = sig[len(sig)-1]`, fail if `hash_type == 0x00` or undefined per BIP-341; `raw_sig = sig[0..len(sig)-1]`.
     - Else: fail script execution.
  4. Compute the 32-byte BIP-341/BIP-342 script-path `TapSighash` `m` (`epoch = 0x00`, `ext_flag = 1`, `tapleaf_hash`, `key_version = 0x00`, `codesep_pos`).
  5. Run the profile verification algorithm below on `(pk_seed, pk_root, m, raw_sig)`. If verification succeeds, push `0x01`; otherwise fail script execution immediately.

### 3. Certified Profiles and Exact Wire Serialization

All four signature lengths are pairwise distinct, enabling unambiguous dispatch without an extra profile tag byte:

| Profile ID | Mode | Radices `w` | `B` | `b_z` | Fixed Sum `S` | `c` (B) | Wire Sig (B) | Exact Verify `SHA-256` Calls | Tight / Cons. QROM Bits |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `wotsc_128_196B_g20` | 1-time UTXO | `1024×12` | 120 | 8 | `7,135` | 4 | **196** | `5,143` | `61.33 / 57.49` |
| `wotsc_128_211B_g12` | 1-time Hybrid | `1024×11 + 512×2` | 128 | 0 | `7,136` | 3 | **211** | `5,141` | `61.33 / 57.49` |
| `wotsc_128_strict_243B_g12` | 1-time Strict Antichain | `1024×5 + 512×10` | 140 | 0 | `6,084` | 3 | **243** | `4,143` | `61.49 / 57.49` |
| `xmss_wotsc_128_q256_325B` | Stateful XMSS (`q = 256`, `h = 8`) | `1024×12` + 8-level tree | 120 | 8 | `7,135` | 4 | **325** | `5,151` | `61.20 / 57.49` |

#### 3.1 `WOTS+C` Wire Layout (`196 B`, `211 B`, `243 B`)

```text
raw_sig = ctr_be (c bytes) || sigma_0 (16 B) || sigma_1 (16 B) || ... || sigma_{l-1} (16 B)
```

- `ctr` is decoded as an unsigned big-endian `c`-byte integer zero-extended to `u32` (`u32BE(ctr)`).
- **Counter-mode XOF digest decoding (`n = 16`, `B = bitlen(prod(w) - 1)`, `T = B + b_z`):**
  1. Compute `num_blocks = ceil(T / 256)` blocks:
     `block_j = SHA256("WOTSC_MSG" || pk_seed || m || u32BE(ctr) || u8(j))` for `j = 0 .. num_blocks - 1`.
  2. Interpret `block_0 || ...` as a big-endian integer and take its low `T` bits: `raw = int_BE(xof_bytes) mod 2^T`.
  3. **Prefix check:** fail unless `(raw >> B) == 0`.
  4. **Domain check:** fail unless `raw < prod(w)` (always true for power-of-two profiles since `prod(w) = 2^B`).
  5. **Mixed-radix extraction:** for `i = 0 .. l - 1`, set `d_i = raw % w_i`, `raw = raw / w_i`. Fail unless `raw == 0` and `sum(d_i) == S`.
- **Chain evaluation:** for `i = 0 .. l - 1`, start with `x = sigma_i` and apply `x = SHA256("WOTSC_F" || pk_seed || u16BE(i) || u16BE(step) || x)[0..16]` for `step = d_i .. w_i - 2` inclusive, yielding `tip_i`.
- **Root check:** fail unless `SHA256("WOTSC_PK" || pk_seed || tip_0 || ... || tip_{l-1})[0..16] == pk_root`.

#### 3.2 Stateful `XMSS-WOTS+C` Wire Layout (`325 B`, `q = 256`, `h = 8`)

```text
raw_sig = leaf_idx (1 B) || wotsc_196B_sig (196 B) || auth_0 (16 B) || ... || auth_7 (16 B)
```

1. Decode `leaf_idx = raw_sig[0]` (`0..=255`).
2. Run the `196 B` `WOTS+C` chain evaluation on `raw_sig[1..197]` to compute `wots_root = SHA256("WOTSC_PK" || pk_seed || tips)[0..16]`.
3. Compute `cur = SHA256("XMSS_LEAF" || pk_seed || u32BE(leaf_idx) || wots_root)[0..16]`.
4. For `level = 1 .. 8`, let `sib = auth_{level-1}`, `pos = idx >> 1`:
   - `(left, right) = (cur, sib)` if `(idx & 1) == 0`, else `(sib, cur)`.
   - `cur = SHA256("XMSS_NODE" || pk_seed || u8(level) || u32BE(pos) || left || right)[0..16]`.
   - `idx = pos`.
5. Fail unless `cur == pk_root`.

### 4. Exact Weight, vBytes, and Validation-Weight (Sigop) Budget

For a standard 1-input (`P2MR`), 2-output (`P2MR`) transaction (`non_witness = 137 B`, `548 WU`):

| Profile | Sig (B) | `m = 0` Wit (B) | `m = 0` WU / vB | `m = 1` Wit (B) | `m = 1` WU / vB | Max `SHA-256` Calls | Calls / Witness Byte (`m = 0`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `wotsc_128_196B_g20` | 196 | 237 | `785 WU` / **197 vB** | 269 | `817 WU` / **205 vB** | `5,143` | `21.70` |
| `wotsc_128_211B_g12` | 211 | 252 | `800 WU` / **200 vB** | 284 | `832 WU` / **208 vB** | `5,141` | `20.40` |
| `wotsc_128_strict_243B_g12` | 243 | 284 | `832 WU` / **208 vB** | 316 | `864 WU` / **216 vB** | `4,143` | `14.59` |
| `xmss_wotsc_128_q256_325B` | 325 | 368 | `916 WU` / **229 vB** | 400 | `948 WU` / **237 vB** | `5,151` | `14.00` |

**Validation-weight (sigop) accounting:** Under BIP-342, each Tapscript signature check consumes `50` from the transaction's `validation_weight = 50 + witness_size` budget. Because every valid `OP_CHECKSIG_WOTSC` signature executes a **strictly constant, message-independent** number of `SHA-256` compressions (`4,143`–`5,151` compressions, ~10–15 µs on hardware SHA-NI; malformed digests fail after a single `SHA-256` call), `OP_CHECKSIG_WOTSC` consumes `50` validation-weight units (or a conservative `150` units if consensus prefers capping worst-case block hashing at `< 1.1 × 10^8` single-block `SHA-256` compressions per 4 MWU block, `< 0.3 s` single-threaded on SHA-NI).

### 5. Deterministic End-to-End Test Vectors

Full machine-verifiable JSON test vectors (including serialized 137-byte non-witness transactions, BIP-341 script-path `TapSighash`, exact `bc1z` addresses, `TapLeaf`/`TapBranch` Merkle proofs, real signed `196 B`, `211 B`, `243 B`, and `325 B` witnesses, and 9 negative tamper vectors) live in [`data/bitcoin_core_p2mr_vectors.json`](../data/bitcoin_core_p2mr_vectors.json) and are verified bit-for-bit by:

```bash
RUSTFLAGS="-D warnings" cargo test --release --manifest-path rust_verifier/Cargo.toml
RUSTFLAGS="-D warnings" cargo run --release --manifest-path rust_verifier/Cargo.toml -- verify-vectors
```

Summary of the five positive end-to-end Bitcoin Core vectors:

| Vector Name | `bc1z` P2MR Address | `ctr` | Sig (B) | Wit (B) | WU | vB |
|---|---|---:|---:|---:|---:|---:|
| `P2MR_WOTSC_196B_m0_SingleLeaf` | `bc1zfyxcyv9qt8lhy9ard89nyafude9suga6ra9ufje4dw3qpc988mfq276eax` | `2137309` | 196 | 237 | 785 | 197 |
| `P2MR_WOTSC_196B_m1_TwoLeaf` | `bc1z6tavfyam0chqgq3px2efk32jc9kf0nvsqhvrnws2suspzjm4trws79gfwr` | `366145` | 196 | 269 | 817 | 205 |
| `P2MR_WOTSC_211B_m1_TwoLeaf` | `bc1z3wlnwxx5uvrmplh0z2wp056tut3ty4fhyk84w8f9mc2zd47l6adqdswvqv` | `8229` | 211 | 284 | 832 | 208 |
| `P2MR_WOTSC_243B_StrictAntichain_m1` | `bc1zrzfft8qcsngq5e6egrmcwnhupy4nnme2ft8quthykug7sm8c9t6s4af07l` | `13592` | 243 | 316 | 864 | 216 |
| `P2MR_XMSS_WOTSC_325B_q256_m1` | `bc1zz8z5gennlsrvtuh92tnyxss6g8e8nt5etul6wndyypdd03d7vxyq3ywtq5` | `315033` | 325 | 400 | 948 | 237 |

### 6. Honest Comparison with Contemporary Post-Quantum Bitcoin Proposals

Raw signature byte size alone does **not** determine protocol suitability; schemes differ substantially in grinding cost, verification hashing, statefulness, recovery semantics, witness structure, and implementation maturity:

| Proposal / Scheme | Security Assumption | PK (B) | Sig (B) | Unified P2MR `m=0` vB (tx/Blk) | Mode & Key Architectural Caveats |
|---|---|---:|---:|---:|---|
| **Ours: `WOTS+C` (`196 B`)** | `SHA-256` only | 32 | **196** | **197** (`5,095`) | 1-time UTXO; `G <= 2^20` grinding, `5,143` verify ops; requires strict 1-time state discipline (no RBF re-sign without XMSS/anchor) |
| **Ours: `WOTS+C` (`211 B`)** | `SHA-256` only | 32 | **211** | **200** (`5,000`) | 1-time hybrid (`b_z = 0`, `G <= 2^12` light grinding, `5,141` verify ops) |
| **Ours: `WOTS+C` Strict (`243 B`)** | `SHA-256` only | 32 | **243** | **208** (`4,807`) | 1-time strict antichain (`\|A_S\| >= 2^128`, `B = 140`, `G <= 2^12`, `4,143` verify ops) |
| **AvilaLabs `P2QOP` (W-leaf)** | `SHA-256` (W) + `secp256k1` (E) | 32 | `266` | `215` (`4,667`)\* | 1-time `16×256` (`S = 2040`, `~748` avg grinding, `~2,060` verify ops); \*native witness-v3 `P2QOP` (`h = 2` 4-key tree) is `126.25 vB`/input (`~222 vB` 1-in 2-out), with `66.00 vB` Schnorr E-path, `41.75 vB` tx-wide followers (`0x04`), dated recovery, and an experimental Bitcoin Core branch |
| **Ours: `XMSS-WOTS+C` (`q = 256`)** | `SHA-256` only | 32 | **325** | **229** (`4,366`) | Stateful 256-leaf tree (`5,151` verify ops); pair with a stateless recovery leaf in `P2MR` for backup safety |
| **`SHRINCS` (BIP-363 Current Spec)** | `SHA-256` only | 48 | `548`–`4,615` (sf) / `5,777` (sl) | `289` (`3,463`) / `1,596` (`626`) | Revised from earlier Aug 2026 `324 B` draft to `48 B` PK and `548 B` min (`w = 16`, 32 chains) for lower verify ops/byte; built-in `5,777 B` stateless fallback protects against lost state |
| **`FALCON-512` (FN-DSA)** | NTRU Lattice + FFT | 897 | `666` | `532` (`1,881`) | Stateless; relies on lattice hardness + floating-point Gaussian sampling; exceeds 520 B element limit |
| **`ML-DSA-44` (FIPS 204)** | Module-LWE / SIS | 1,312 | `2,420` | `1,074` (`931`) | Stateless NIST Cat-2 standard; large PK penalizes BIP-360 P2MR witnesses |
| **`SLH-DSA-SHA2-128s` (FIPS 205)** | `SHA-256` only | 32 | `7,856` | `2,112` (`473`) | Stateless NIST standard (`q = 2^64`), zero grinding, highest block-space cost |

## Security & Operational Considerations

1. **Strict one-time / stateful discipline:** A `WOTS+C` key (`196 B`, `211 B`, `243 B`) MUST NEVER sign two distinct sighashes. Wallets requiring Replace-by-Fee (RBF), multi-device signing, or seed-only recovery MUST use either stateful `XMSS-WOTS+C` (`325 B`, `q = 256`) with durable monotonic counters and fee-bump anchors (P2A / TRUC), a `SHRINCS`-style stateless fallback leaf inside the `P2MR` Merkle tree, or a fully stateless `BTC-SLH-DSA-C` leaf.
2. **Conservative chain-hybrid QROM margin:** As formally proved in `BtcPQSigs/QuantumEUFCMA.lean`, high-radix `w = 1024` profiles achieve `61.33` tight QROM bits (matching NIST FIPS 205 `128s` at `61.20` bits) and `57.49` conservative standard-model chain-hybrid QROM bits (`-2.84` bits vs. FIPS 205's `60.33` due to the `1/2 log2(w_max)` chain-hybrid factor). Deployments prioritizing maximum conservative standard-model margin should select lower-radix certified profiles (e.g., `w <= 64` at `59.47` conservative QROM bits).
3. **Research status:** This Draft BIP and its reference implementations are research artifacts and have not been audited for mainnet deployment.
