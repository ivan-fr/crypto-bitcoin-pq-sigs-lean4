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

This document specifies `OP_CHECKSIG_WOTSC` (`0xbc`, redefining Tapscript `OP_SUCCESS188`), a post-quantum hash-based signature verification opcode operating inside Bitcoin BIP-360 Pay-to-Merkle-Root (`P2MR`, witness version 2, `bc1z`) script-path spends. Relying exclusively on FIPS 180-4 `SHA-256`, it defines eight consensus signature profiles (`0x01`–`0x08`)—all strictly below Tapscript's existing 520-byte `MAX_SCRIPT_ELEMENT_SIZE` limit: five length-dispatched primary profiles (`0x01` `196 B`, `0x02` `211 B`, `0x03` `243 B` strict antichain, `0x08` `259 B` fast-verify at `1,493` SHA-256 calls / `46.05 µs` on ARM64, and `0x04` stateful 256-leaf `XMSS-WOTS+C` at `325 B`) authenticated by 32-byte untagged public-key commitments (`16 B pk_seed || 16 B pk_root`), plus explicit 33-byte profile-tagged public-key commitments (`1 B profile_tag || 16 B pk_seed || 16 B pk_root`, `profile_tag ∈ {0x01..0x08}`) that wire three stars-and-bars near-optimal / fast-verify extensions (`0x05` `196 B` at `4,463` ops, `0x06` `243 B` at `1,592` ops, and `0x07` `258 B` at `1,804` ops / `G <= 2^10`) directly into `OP_CHECKSIG_WOTSC` with zero wire-length ambiguity and only `+1 WU` witness overhead. All mathematical invariants, universal inclusion-exclusion-to-DP equivalence (`ieCountHybrid_eq_dpCount`), universal stars-and-bars information-theoretic lower bounds, exact counter-mode XOF bijection, exact instrumented `SHA-256` invocation counting (`verifyWotsCCounted_snd_exact_of_accept`), and stylized QROM/ROM accounting bounds across all 46 profiles are formally certified in pure-kernel Lean 4.37.0 (**261/261 audited public theorems — 100% coverage**), cross-verified across zero-dependency Rust (`rust_verifier/`), strict C99 (`c99/`), Julia (`julia/`), and zero-float Python (`python/`), and implemented in a live experimental Bitcoin Core `v30.5` branch ([`ivan-fr/bitcoin-p2mr-wotsc`](https://github.com/ivan-fr/bitcoin-p2mr-wotsc), branch `p2mr-wotsc`, aligned with draft BIP-360 v0.13.0 P2MR consensus rules plus explicitly delimited experimental `OP_CHECKSIG_WOTSC` and relay-policy extensions) with automated 10/10 live `regtest`-to-Rust cross-verification in CI.

## Motivation

BIP-360 `P2MR` removes Taproot's exposed key-path public key by committing outputs solely to a 32-byte Merkle root (`OP_2 <32B root>`), eliminating long-exposure quantum key harvesting. However, BIP-360 itself defines no post-quantum signature opcode, and revealing a public key inside a `P2MR` witness leaf script penalizes lattice schemes (`ML-DSA-44`: `1,312 B` PK + `2,420 B` sig; `FALCON-512`: `897 B` PK + `666 B` sig) relative to 32-byte hash-based keys.

Pure-`SHA-256` hash-based signatures require no new algebraic hardness assumptions, no floating-point Gaussian sampling, and reuse Bitcoin's existing consensus hash primitive. By pairing exact counter-mode `SHA-256` XOF digest decoding with power-of-two hybrid radices and asymmetric fixed-sum slices, `WOTS+C` (`196 B`–`259 B`) and stateful `XMSS-WOTS+C` (`325 B`, `q = 256`) achieve 197–237 vB for standard 1-in, 2-out `P2MR` transactions while remaining under Tapscript's 520-byte stack element limit.

## Specification

### 1. Integration with BIP-360 P2MR

This proposal builds directly on BIP-341, BIP-342, BIP-350, and draft BIP-360 Version 0.13.0 (`P2MR`, December 4, 2026):

- **Output `scriptPubKey`:** `OP_2 (0x52) || PUSH32 (0x20) || merkle_root (32 B)` (34 bytes).
- **Address encoding:** BIP-350 Bech32m with witness version `2` (`bc1z...` on mainnet).
- **Leaf hash:** `TapLeaf(v, script) = TaggedHash("TapLeaf", v || CompactSize(len(script)) || script)`, using `v = control_block[0] & 0xfe` and canonical Bitcoin `CompactSize` (non-minimal encodings are invalid).
- **Branch hash:** `TapBranch(a, b) = TaggedHash("TapBranch", min(a, b) || max(a, b))`, with bytewise lexicographic ordering.
- **Witness stack:** `[sig, leaf_script, control_block]` (after optional BIP-341 annex stripping), where `control_block = (leaf_version | 0x01) || sib_0 || ... || sib_{m-1}` has length `1 + 32 * m` (`0 <= m <= 128`, mandatory LSB `(control_block[0] & 0x01) == 1` per BIP-360 v0.13.0 — i.e., `0xc1` for Tapscript leaf version `0xc0`, no 32-byte internal key, depth-zero scripts executed normally).
- **Experimental extensions outside BIP-360 itself:** BIP-360 v0.13.0 defines no post-quantum signature opcode; this proposal specifies `OP_CHECKSIG_WOTSC` (`0xbc`) as a separate Tapscript extension, and the companion `bitcoin-p2mr-wotsc` branch raises the `regtest` mempool relay-policy stack-item cap for P2MR leaf version `0xc0` to `MAX_SCRIPT_ELEMENT_SIZE` (`520 B`).

### 2. Tapscript Leaf Version and `OP_CHECKSIG_WOTSC` (`0xbc`)

- **Leaf version:** Standard Tapscript `0xc0` (all eight profiles `0x01`–`0x08` are `<= 325 B <= 520 B`, requiring no change to `MAX_SCRIPT_ELEMENT_SIZE`). Future stateless `BTC-SLH-DSA-C` profiles (`> 520 B`) are deferred to a separate leaf version (e.g., `0xc2`) that lifts the 520-byte element limit.
- **Opcode:** `0xbc` (previously `OP_SUCCESS188` in BIP-342 Tapscript `0xc0`) is redefined as `OP_CHECKSIG_WOTSC`.
- **Canonical leaf scripts:**
  - **Untagged 32-byte public key (34-byte leaf script, backward-compatible length dispatch over `0x01`, `0x02`, `0x03`, `0x04`, `0x08`):**
    ```text
    PUSH32 (0x20) || pk_seed (16 B) || pk_root (16 B) || OP_CHECKSIG_WOTSC (0xbc)
    ```
  - **Profile-tagged 33-byte public key (35-byte leaf script, explicit tag dispatch over ALL 8 profiles `0x01`–`0x08`, `+1 WU` witness overhead):**
    ```text
    PUSH33 (0x21) || profile_tag (1 B) || pk_seed (16 B) || pk_root (16 B) || OP_CHECKSIG_WOTSC (0xbc)
    ```
- **Stack semantics:** `OP_CHECKSIG_WOTSC` pops `pubkey` (top of stack) and `sig` (second item):
  1. If `sig` is empty (`0 B`), push `0x00` (empty byte vector, standard Tapscript failed-checksig behavior) and continue.
  2. Parse `pubkey`:
     - If `len(pubkey) == 32`: `opt_tag = None`, `pk_seed = pubkey[0..16]`, `pk_root = pubkey[16..32]`.
     - Else if `len(pubkey) == 33` and `pubkey[0] ∈ {0x01..0x08}`: `opt_tag = Some(pubkey[0])`, `pk_seed = pubkey[1..17]`, `pk_root = pubkey[17..33]`.
     - Else: fail script execution (`SCRIPT_ERR_PUBKEYTYPE`).
  3. Determine `(profile, hash_type, raw_sig)`:
     - **Untagged mode (`opt_tag == None`):**
       - If `len(sig) ∈ {196, 211, 243, 259, 325}`: `hash_type = 0x00` (`SIGHASH_DEFAULT`), `raw_sig = sig`, profile dispatched by exact length (`196 -> 0x01`, `211 -> 0x02`, `243 -> 0x03`, `259 -> 0x08`, `325 -> 0x04`).
       - Else if `len(sig) ∈ {197, 212, 244, 260, 326}`: `hash_type = sig[len(sig)-1]`, fail if `hash_type == 0x00` or undefined per BIP-341 (`∉ {0x01, 0x02, 0x03, 0x81, 0x82, 0x83}`); `raw_sig = sig[0..len(sig)-1]`.
       - Else: fail script execution (`SCRIPT_ERR_WOTSC_SIG_SIZE`).
     - **Tagged mode (`opt_tag == Some(tag)`):** let `expected_len` be the exact raw signature length for `tag` (`0x01 -> 196`, `0x02 -> 211`, `0x03 -> 243`, `0x04 -> 325`, `0x05 -> 196`, `0x06 -> 243`, `0x07 -> 258`, `0x08 -> 259`).
       - If `len(sig) == expected_len`: `hash_type = 0x00` (`SIGHASH_DEFAULT`), `raw_sig = sig`.
       - Else if `len(sig) == expected_len + 1`: `hash_type = sig[expected_len]`, fail if `hash_type == 0x00` or undefined per BIP-341; `raw_sig = sig[0..expected_len]`.
       - Else: fail script execution (`SCRIPT_ERR_WOTSC_SIG_SIZE`).
  4. Compute the 32-byte BIP-341/BIP-342 script-path `TapSighash` `m` (`epoch = 0x00`, `ext_flag = 1`, `tapleaf_hash`, `key_version = 0x00`, `codesep_pos`).
  5. Run the selected profile verification algorithm below on `(pk_seed, pk_root, m, raw_sig)`. If verification succeeds, push `0x01`; otherwise fail script execution immediately (`SCRIPT_ERR_WOTSC_SIG`).

### 3. Certified Profiles and Exact Wire Serialization

All five primary consensus signature lengths (`196`, `211`, `243`, `259`, `325` B) are pairwise distinct, enabling unambiguous length-based dispatch in `OP_CHECKSIG_WOTSC` without an extra profile tag byte:

| Profile ID | Mode | Radices `w` | `B` | `b_z` | Fixed Sum `S` | `c` (B) | Wire Sig (B) | Exact Verify `SHA-256` Calls | Real `bitcoind` C++ Verify (ARM64 / x86\_64) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `wotsc_128_196B_g20` (`0x01`) | 1-time UTXO (`G <= 2^20`) | `1024×12` | 120 | 8 | `7,135` | 4 | **196** | `5,143` | `153.53 µs` / `356.05 µs` |
| `wotsc_128_211B_g12` (`0x02`) | 1-time Hybrid (`G <= 2^12`) | `1024×11 + 512×2` | 128 | 0 | `7,136` | 3 | **211** | `5,141` | `152.9 µs` / — |
| `wotsc_128_strict_243B_g12` (`0x03`) | 1-time Strict Antichain (`G <= 2^12`) | `1024×5 + 512×10` | 140 | 0 | `6,084` | 3 | **243** | `4,143` | `123.2 µs` / — |
| `wotsc_128_fast_259B_g12` (`0x08`) | 1-time Fast-Verify (`G <= 2^12`) | `256×16` | 128 | 0 | `2,589` | 3 | **259** | **1,493** | **46.05 µs** (`21,717/s`) / **103.27 µs** (`9,683/s`) |
| `xmss_wotsc_128_q256_325B` (`0x04`) | Stateful XMSS (`q = 256`, `h = 8`) | `1024×12` + 8-level tree | 120 | 8 | `7,135` | 4 | **325** | `5,151` | `152.6 µs` / — |

#### Additional Stars-and-Bars Near-Optimal & Fast-Verify Profiles (`0x05`, `0x06`, `0x07`)

Also certified in Lean 4 (`WotsCExactDP.lean`, `StarsAndBarsBound.lean`), implemented in `rust_verifier/src/lib.rs`, and benchmarked in `bitcoin-p2mr-wotsc/src/script/wotsc.cpp` (`VerifyProfile`):

| Profile ID | Mode (Domain-Uniform `W/N` vs. Raw XOF `2^B/N`) | Radices `w` | `B` / `b_z` | Fixed Sum `S` (`max_sum`) | `c` (B) | Wire Sig (B) | Exact Verify `SHA-256` Calls (Compressions) | Real `bitcoind` C++ Verify (ARM64 / x86\_64) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `wotsc_128_opt_196B_g20` (`0x05`) | Near-Opt `196 B` (`W/N = 1,047,952.75 <= 2^20`, raw XOF `2^129/N = 2,095,886.23 <= 2^21`) | `1626×6 + 1625×6` | `129 / 0` | `15,033` (`19,494`) | 4 | **196** | **4,463** (`4,467`) | **136.71 µs** / **319.90 µs** (`-11%` vs `0x01`!) |
| `wotsc_128_fast_243B_g16` (`0x06`) | Fast Hybrid `243 B` (`W/N = 65,419.05 <= 2^16`, raw XOF `2^129/N = 130,668.33 <= 2^17`) | `371×8 + 370×7` | `129 / 0` | `3,953` (`5,543`) | 3 | **243** | **1,592** (`1,597`) | **48.26 µs** (`20,719/s`) / **119.53 µs** (`8,366/s`) |
| `wotsc_128_fast_258B_g10` (`0x07`) | Low-Grind Fast `258 B` (`W/N = 2^128/N = 1,023.25 <= 2^10`) | `256×16` | `128 / 0` | `2,278` (`4,080`) | 2 | **258** | **1,804** (`1,809`) | **55.58 µs** (`17,992/s`) / **135.18 µs** (`7,397/s`) |

*Grinding-metric distinction:* For power-of-two profiles (`0x01`–`0x04`, `0x07`, `259 B`), `W = 2^B`, so domain-uniform grinding `W / N` and raw single-draw XOF rejection-sampling grinding `2^B / N` coincide identically (`259 B`: `W/N = 2^128/N = 4,079.75 <= 2^12`). For non-power-of-two consecutive hybrids (`0x05`, `0x06`), `2^128 < W < 2^129`, so raw single-draw `2^129` XOF trials carry an exact `2^129 / W ≈ 2×` rejection factor relative to domain-uniform draws `W / N`.

By our Lean-proved universal **Stars-and-Bars Information-Theoretic Lower Bound** (`StarsAndBarsBound.lean`), ANY 12-chain (`196 B`) 128-bit fixed-sum `WOTS+C` scheme requires at least `V >= V_SB = 4,426` chain hashes at `G <= 2^20` and `V >= V_SB = 3,439` at `G <= 2^24` (the sharp integer thresholds of the relaxed binomial inequality `C(V + 11, 11) * 2^G >= 2^128`, not claimed attained by finite radices; and `V <= 2,060` is mathematically impossible for any `G <= 2^32`). Profile `0x05` (`4,461` chain hashes) lands within **`0.79%`** of the universal `V_SB = 4,426` lower bound, while `0x06`, `0x07`, and `259 B` strictly dominate AvilaLabs `P2QOP` (`266 B` / `~2,060` compressions) on **both** size and verification cost simultaneously (noting that compression counts include message + root compression excluding transaction validation, and no common comparative benchmark or equivalence of full protocol guarantees is claimed).

#### 3.1 `WOTS+C` Wire Layout (`196 B`, `211 B`, `243 B`, `259 B`, plus `0x05`–`0x07`)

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

| Profile | PK Mode | Sig (B) | `m = 0` Wit (B) | `m = 0` WU / vB | `m = 1` Wit (B) | `m = 1` WU / vB | Max `SHA-256` Calls | Calls / Witness Byte (`m = 0`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `wotsc_128_196B_g20` (`0x01`) | 32 B untagged | 196 | 237 | `785 WU` / **197 vB** | 269 | `817 WU` / **205 vB** | `5,143` | `21.70` |
| `wotsc_128_opt_196B_g20` (`0x05`) | 33 B tagged (`+1 WU`) | 196 | 238 | `786 WU` / **197 vB** | 270 | `818 WU` / **205 vB** | **4,463** | `18.75` |
| `wotsc_128_211B_g12` (`0x02`) | 32 B untagged | 211 | 252 | `800 WU` / **200 vB** | 284 | `832 WU` / **208 vB** | `5,141` | `20.40` |
| `wotsc_128_strict_243B_g12` (`0x03`) | 32 B untagged | 243 | 284 | `832 WU` / **208 vB** | 316 | `864 WU` / **216 vB** | `4,143` | `14.59` |
| `wotsc_128_fast_243B_g16` (`0x06`) | 33 B tagged (`+1 WU`) | 243 | 285 | `833 WU` / **209 vB** | 317 | `865 WU` / **217 vB** | **1,592** | **5.59** |
| `wotsc_128_fast_258B_g10` (`0x07`) | 33 B tagged (`+1 WU`) | 258 | 302 | `850 WU` / **213 vB** | 334 | `882 WU` / **221 vB** | **1,804** | **5.97** |
| `wotsc_128_fast_259B_g12` (`0x08`) | 32 B untagged | 259 | 302 | `850 WU` / **213 vB** | 334 | `882 WU` / **221 vB** | **1,493** | **4.94** |
| `xmss_wotsc_128_q256_325B` (`0x04`) | 32 B untagged | 325 | 368 | `916 WU` / **229 vB** | 400 | `948 WU` / **237 vB** | `5,151` | `14.00` |

**Experimental Bitcoin Core `v30.5` Implementation & Live `bitcoind -regtest` Cross-Verification:**
A live C++20 implementation of BIP-360 `P2MR` (`OP_2`) + `OP_CHECKSIG_WOTSC` (`0xbc`) is published at [`https://github.com/ivan-fr/bitcoin-p2mr-wotsc`](https://github.com/ivan-fr/bitcoin-p2mr-wotsc) (branch `p2mr-wotsc`):
- `test_bitcoin --run_test=wotsc_tests`: **5/5** unit/vector/tagged-profile/benchmark suites pass (validating all **10/10** positive + **16/16** negative vectors from the byte-for-byte identical shared JSON); a targeted subset of **70** Bitcoin Core consensus/script regression suites passes with 0 regressions (**75** targeted Boost cases total).
- `test/functional/feature_p2mr_wotsc.py` on live `bitcoind -regtest`: mines **10** valid P2MR spends covering all 8 profiles (`0x01`–`0x08`, including 33-byte tagged `0x05`–`0x07`) into blocks, rejects adversarial tamper classes, confirms exact `getrawtransaction` weight/vsize (`196 B m=0`: `785 WU / 197 vB`; `259 B fast m=0`: `850 WU / 213 vB`; `325 B XMSS m=1`: `948 WU / 237 vB`; 33-byte tagged `0x05`/`0x06`/`0x07`: `786`/`833`/`850 WU`), and passes all **10/10** confirmed on-chain `txinwitness` stacks (plus 40/40 tampered rejections) directly into the compiled zero-dependency Rust CLI (`btc-pq-sigs-verifier verify-witness`) in CI.
- Measured C++ `CSHA256` wall-clock verification latency (`test_bitcoin`): **`46.05 µs`** (`21,717/s` ARM64) / **`103.27 µs`** (`9,683/s` x86\_64) for `259 B` fast; **`48.26 µs`** / **`119.53 µs`** for `0x06` (`243 B`); **`55.58 µs`** / **`135.18 µs`** for `0x07` (`258 B`); **`136.71 µs`** / **`319.90 µs`** for `0x05` (`196 B` opt, `-11%` real CPU time vs `0x01`'s `153.53 µs` / `356.05 µs`).

**Validation-weight (sigop) accounting:** Under BIP-342, each Tapscript signature check consumes `50` from the transaction's `validation_weight = 50 + witness_size` budget (enforced in consensus in `bitcoin-p2mr-wotsc`). Because every valid `OP_CHECKSIG_WOTSC` signature executes a **strictly constant, message-independent** number of `SHA-256` compressions (`1,493`–`5,151` compressions, `46`–`154 µs` on ARM64 SHA-NI and `103`–`356 µs` on x86\_64; malformed digests fail after a single `SHA-256` call), even a full 4 MWU block of fast-verify `259 B` spends validates in `< 0.22 s` single-threaded on ARM64!

### 5. Deterministic End-to-End Test Vectors

Full machine-verifiable JSON test vectors (including serialized 137-byte non-witness transactions, BIP-341 script-path `TapSighash`, exact `bc1z` addresses, `TapLeaf`/`TapBranch` Merkle proofs, real signed witnesses across **all 8 profiles `0x01`–`0x08`** for both 32-byte untagged and 33-byte profile-tagged public keys, and **16** negative tamper vectors covering CompactSize, Bech32m, tagged hashes, counter/chain/sibling/sighash mutations, zero BIP-360 v0.13.0 P2MR parity `0xc0`, cross-tag mismatch `0x05->0x01`, and unknown tag `0x09`) live in [`data/bitcoin_core_p2mr_vectors.json`](../data/bitcoin_core_p2mr_vectors.json) (byte-for-byte identical to `src/test/data/p2mr_wotsc_vectors.json` in `bitcoin-p2mr-wotsc`) and are verified bit-for-bit by:

```bash
RUSTFLAGS="-D warnings" cargo test --release --manifest-path rust_verifier/Cargo.toml
RUSTFLAGS="-D warnings" cargo run --release --manifest-path rust_verifier/Cargo.toml -- verify-vectors
# Direct single-witness verification (used by bitcoin-p2mr-wotsc regtest CI for 10/10 live cross-verification):
./rust_verifier/target/release/btc-pq-sigs-verifier verify-witness <spk_hex> <sig_hex> <leaf_script_hex> <control_block_hex> <sighash_hex> [expected_profile_id]
```

Summary of all ten positive end-to-end Bitcoin Core vectors (covering all 8 profiles `0x01`–`0x08`):

| Vector Name | Tag / PK Mode | `bc1z` P2MR Address | `ctr` | Sig (B) | Wit (B) | WU | vB |
|---|---|---|---:|---:|---:|---:|---:|
| `P2MR_WOTSC_196B_m0_SingleLeaf` | `0x01` (32 B) | `bc1zfyxcyv9qt8lhy9ard89nyafude9suga6ra9ufje4dw3qpc988mfq276eax` | `2137309` | 196 | 237 | 785 | 197 |
| `P2MR_WOTSC_196B_m1_TwoLeaf` | `0x01` (32 B) | `bc1z6tavfyam0chqgq3px2efk32jc9kf0nvsqhvrnws2suspzjm4trws79gfwr` | `366145` | 196 | 269 | 817 | 205 |
| `P2MR_WOTSC_211B_m1_TwoLeaf` | `0x02` (32 B) | `bc1z3wlnwxx5uvrmplh0z2wp056tut3ty4fhyk84w8f9mc2zd47l6adqdswvqv` | `8229` | 211 | 284 | 832 | 208 |
| `P2MR_WOTSC_243B_StrictAntichain_m1` | `0x03` (32 B) | `bc1zrzfft8qcsngq5e6egrmcwnhupy4nnme2ft8quthykug7sm8c9t6s4af07l` | `13592` | 243 | 316 | 864 | 216 |
| `P2MR_XMSS_WOTSC_325B_q256_m1` | `0x04` (32 B) | `bc1zz8z5gennlsrvtuh92tnyxss6g8e8nt5etul6wndyypdd03d7vxyq3ywtq5` | `315033` | 325 | 400 | 948 | 237 |
| `P2MR_WOTSC_259B_Fast_m0_SingleLeaf` | `0x08` (32 B) | `bc1zcxrajync5xz88yvvern70p4jsa89095etk8df55m4kgfcs0cw2nq0u72xe` | `1773` | 259 | 302 | 850 | 213 |
| `P2MR_WOTSC_259B_Fast_m1_TwoLeaf` | `0x08` (32 B) | `bc1zdjht6s3xarl2yacmnp3vv3rqdt0nra0l97xmkylu54s8764ngwcss8mjfe` | `4982` | 259 | 334 | 882 | 221 |
| `P2MR_WOTSC_196B_Opt_0x05_Tagged_m0` | `0x05` (33 B) | `bc1zanrfsv64sfu9cq4jp8h4wjaww5h0nvhfug2jp8vlczf96d2pz8esfh5h4g` | `1356074` | 196 | 238 | 786 | 197 |
| `P2MR_WOTSC_243B_Fast_0x06_Tagged_m0` | `0x06` (33 B) | `bc1zcrgjhns06dqgj0555wvtas2xyad68qwl4n4yu6tlvlpjglu8ng9qdgmxtf` | `19275` | 243 | 285 | 833 | 209 |
| `P2MR_WOTSC_258B_LowGrind_0x07_Tagged_m0` | `0x07` (33 B) | `bc1z4vuf9stegcqnt98m8fsyzjt7dacmkwdylvcrg7tv4kgmsnv2srtqxe2ec6` | `344` | 258 | 302 | 850 | 213 |

### 6. Honest Comparison with Contemporary Post-Quantum Bitcoin Proposals

Raw signature byte size alone does **not** determine protocol suitability; schemes differ substantially in grinding cost, verification hashing, statefulness, recovery semantics, witness structure, and implementation maturity:

| Proposal / Scheme | Security Assumption | PK (B) | Sig (B) | Unified P2MR `m=0` vB (tx/Blk) | Mode & Key Architectural Caveats |
|---|---|---:|---:|---:|---|
| **Ours: `WOTS+C` (`196 B`)** | `SHA-256` only | 32 | **196** | **197** (`5,095`) | 1-time UTXO; `G <= 2^20` grinding, `5,143` verify ops; requires strict 1-time state discipline (no RBF re-sign without XMSS/anchor) |
| **Ours: `WOTS+C` (`211 B`)** | `SHA-256` only | 32 | **211** | **200** (`5,000`) | 1-time hybrid (`b_z = 0`, `G <= 2^12` light grinding, `5,141` verify ops) |
| **Ours: `WOTS+C` Strict (`243 B`)** | `SHA-256` only | 32 | **243** | **208** (`4,807`) | 1-time strict antichain (`\|A_S\| >= 2^128`, `B = 140`, `G <= 2^12`, `4,143` verify ops) |
| **Ours: `WOTS+C` (`196 B`, `0x05` opt)** | `SHA-256` only | 32 | **196** | **197** (`5,095`) | 1-time UTXO; `1626^6·1625^6` (`W/N <= 2^20`, raw XOF `2^129/N <= 2^21`), **`4,463` verify ops** (`136.71 µs` ARM64, within `0.79%` of universal stars-and-bars limit `4,426`; QROM `61.41` T / `57.16` C) |
| **Ours: `WOTS+C` (`243 B`, `0x06` fast)** | `SHA-256` only | 32 | **243** | **208** (`4,807`) | 1-time fast hybrid (`371^8·370^7`, `W/N <= 2^16`, raw XOF `2^129/N <= 2^17`, **`1,592` ops**, `48.26 µs` ARM64; QROM `61.41` T / `58.22` C); strictly beats AvilaLabs on **both** size (`-8.6%`) and verify (`-22.7%`) |
| **Ours: `WOTS+C` (`258 B`, `0x07` `G<=2^10`)** | `SHA-256` only | 32 | **258** | **213** (`4,711`) | 1-time low-grind (`256^16`, `W/N = 2^128/N <= 1,024`, **`1,804` ops**, `55.58 µs` ARM64; QROM `61.33` T / `58.49` C); strictly beats AvilaLabs on **both** size (`-3.0%`) and verify (`-12.4%`) |
| **Ours: `WOTS+C` (`259 B`, `G<=2^12` fast)** | `SHA-256` only | 32 | **259** | **213** (`4,705`) | 1-time fast consensus (`256^16`, `W/N = 2^128/N <= 4,096`, **`1,493` ops**, **`46.05 µs`** ARM64 / `21,717/s`; QROM `61.33` T / `58.49` C); live in `bitcoin-p2mr-wotsc` |
| **AvilaLabs `P2QOP` (W-leaf)** | `SHA-256` (W) + `secp256k1` (E) | 32 | `266` | `215` (`4,667`)\* | 1-time `16×256` (`S = 2040`, `~748` avg grinding, `~2,060` verify ops); \*native witness-v3 `P2QOP` (`h = 2` 4-key tree) is `126.25 vB`/input (`~222 vB` 1-in 2-out), with `66.00 vB` Schnorr E-path, `41.75 vB` tx-wide followers (`0x04`), dated recovery, and an experimental Bitcoin Core branch |
| **Ours: `XMSS-WOTS+C` (`q = 256`)** | `SHA-256` only | 32 | **325** | **229** (`4,366`) | Stateful 256-leaf tree (`5,151` verify ops); pair with a stateless recovery leaf in `P2MR` for backup safety |
| **`SHRINCS` (BIP-363 v0.2.0)** | `SHA-256` only | 48 | `548`–`4,615` (sf) / `5,777` (sl) | `289` (`3,463`) / `1,596` (`626`) | BIP-363 v0.2.0 (`bitcoin/bips` PR #2407 / `SHRINCS/shrincs-bip`, Dec. 2026): `48 B` PK, `548–4,615 B` stateful FXMSS (`w = 16`, 32 chains, `255–509` compressions), and `5,777 B` stateless SLH-DSA (`q = 2^40`, `467–2,792` compressions), superseding the Aug. 2026 `324 B` draft |
| **`FALCON-512` (FN-DSA)** | NTRU Lattice + FFT | 897 | `666` | `532` (`1,881`) | Stateless; relies on lattice hardness + floating-point Gaussian sampling; exceeds 520 B element limit |
| **`ML-DSA-44` (FIPS 204)** | Module-LWE / SIS | 1,312 | `2,420` | `1,074` (`931`) | Stateless NIST Cat-2 standard; large PK penalizes BIP-360 P2MR witnesses |
| **`SLH-DSA-SHA2-128s` (FIPS 205)** | `SHA-256` only | 32 | `7,856` | `2,112` (`473`) | Stateless NIST standard (`q = 2^64`), zero grinding, highest block-space cost |

## Security & Operational Considerations

1. **Strict one-time / stateful discipline:** A `WOTS+C` key (`196 B`, `211 B`, `243 B`, `258 B`, `259 B`) MUST NEVER sign two distinct sighashes. Wallets requiring Replace-by-Fee (RBF), multi-device signing, or seed-only recovery MUST use either stateful `XMSS-WOTS+C` (`325 B`, `q = 256`) with durable monotonic counters and fee-bump anchors (P2A / TRUC), a `SHRINCS`-style stateless recovery leaf inside the `P2MR` Merkle tree, or a fully stateless `BTC-SLH-DSA-C` leaf.
2. **Conservative chain-hybrid QROM margin:** As machine-audited in `BtcPQSigs/QuantumEUFCMA.lean` under our declared stylized per-primitive accounting model across all 46 profiles, high-radix `w = 1024` profiles achieve `61.33` tight QROM model bits (matching NIST FIPS 205 `128s` at `61.20` bits) and `57.49` conservative chain-hybrid QROM model bits (`-2.84` bits vs. FIPS 205's `60.33` due to the `1/2 log2(w_max)` chain-hybrid factor), while `0x05` (`w_max = 1626, B = 129`) achieves `61.41` tight / `57.16` conservative model bits, `0x06` (`w_max = 371, B = 129`) achieves `61.41` tight / `58.22` conservative model bits, and `0x07` / `259 B` (`w_max = 256`) achieve `61.33` tight / `58.49` conservative model bits. Deployments prioritizing maximum conservative standard-model margin should select lower-radix certified profiles (e.g., `w <= 64` at `59.47` conservative model bits).
3. **Research status:** This Draft BIP and its reference implementations are research artifacts and have not been audited for mainnet deployment.
