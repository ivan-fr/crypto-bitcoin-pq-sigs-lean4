# Pure-Kernel Lean 4 Certification and Exact Finite-Grid Pareto Analysis of Hash-Based Post-Quantum Signatures for Bitcoin BIP-360

[![Author](https://img.shields.io/badge/Author-Ivan%20Be%C5%A1evi%C4%87-blue.svg)](https://orcid.org/0009-0004-4124-1465)
[![Affiliation](https://img.shields.io/badge/Affiliation-Independent%20Researcher-informational.svg)]()
[![Lean 4](https://img.shields.io/badge/Lean-4.37.0%20(Zero%20Mathlib)-blueviolet.svg)](./lean-toolchain)
[![Audited Theorems](https://img.shields.io/badge/Audited%20Theorems-265%2F265%20Pure--Kernel-brightgreen.svg)](./BtcPQSigs/Audit.lean)
[![Version](https://img.shields.io/badge/Version-v1.6.5-orange.svg)](./CITATION.cff)
[![Bitcoin Core Branch](https://img.shields.io/badge/Bitcoin%20Core-v30.5%20p2mr--wotsc-blue.svg)](https://github.com/ivan-fr/bitcoin-p2mr-wotsc)
[![License](https://img.shields.io/badge/License-MIT-green.svg)](./LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID [`0009-0004-4124-1465`](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)  
**Manuscript:** [`paper/Bitcoin_PQ_Sigs_Lean4.pdf`](./paper/Bitcoin_PQ_Sigs_Lean4.pdf) ([LaTeX source](./paper/Bitcoin_PQ_Sigs_Lean4.tex))  
**Draft BIP:** [`bip/bip-p2mr-wotsc.md`](./bip/bip-p2mr-wotsc.md) (`OP_CHECKSIG_WOTSC`, `0xbc` over BIP-360 P2MR)  
**Live Experimental Bitcoin Core `v30.5` Branch:** [`https://github.com/ivan-fr/bitcoin-p2mr-wotsc`](https://github.com/ivan-fr/bitcoin-p2mr-wotsc) (branch `p2mr-wotsc`, with 10/10 live `regtest`-to-Rust cross-verification in CI)

---

## Overview & Key Verified Results (`v1.6.5`)

This repository contains the complete, self-contained **pure-kernel Lean 4.37.0 formalization** (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, **265/265 audited public theorems — 100% coverage enforced in CI** across 9 modules), including a **universal pure-kernel inclusion-exclusion-to-DP equivalence theorem** (`ieCountHybrid_eq_dpCount` and `ieCountHybrid_eq_countValidSum`, universally proving for all `w1 ≥ 1, w2 ≥ 1, l1, l2, S` that the fast inclusion-exclusion count used in every numeric record certificate equals both `dpCount` and the explicit Cartesian enumeration `countValidSum`), a **universal end-to-end `FORS+C` checker soundness theorem** (`certifyForsC_sound`, formally proving `certifyForsC ... = true → forsCExactProb ... ≤ 2^(-λ)` in exact `RatQ`), a **universal Stars-and-Bars information-theoretic verification-cost lower bound** (`BtcPQSigs/StarsAndBarsBound.lean`), exact certification of **four new fast-verify / information-theoretically near-optimal profiles** (`0x05` `196 B` at `4,463` ops, `0x06` `243 B` at `1,592` ops, `0x07` `258 B` at `1,804` ops / `G <= 2^10`, and `259 B` at `1,493` ops / `G <= 2^12`), **deterministic 1-time `WOTS+C` / `TapBranch` witness extraction, pairwise-disjoint abstract fixed-index Merkle+`WOTS+C` and `d`-layer hypertree structural dichotomies (retaining all supplied bottom/layer roots, leaf keys, and query records), non-vacuous symbolic `RatQ` ROM/QROM advantage-composition & work-factor arithmetic, and exact `0.01`-bit stylized accounting across all 46 profiles**, a **Draft Bitcoin Improvement Proposal** ([`bip/bip-p2mr-wotsc.md`](./bip/bip-p2mr-wotsc.md)), a **live experimental Bitcoin Core `v30.5` implementation & `bitcoind -regtest` benchmark suite** ([`ivan-fr/bitcoin-p2mr-wotsc`](https://github.com/ivan-fr/bitcoin-p2mr-wotsc), branch `p2mr-wotsc`, aligned with official draft BIP-360 v0.13.0 P2MR rules including mandatory control-byte LSB `c[0] & 1 == 1`, plus explicitly documented experimental `OP_CHECKSIG_WOTSC` and 520-byte relay-policy extensions), a **zero-dependency, `#![forbid(unsafe_code)]` Rust reference implementation & verifier** (`rust_verifier/`, supporting both 32-byte untagged and 33-byte profile-tagged public keys across all 8 profiles `0x01`–`0x08` + direct `verify-witness` CLI), **end-to-end Bitcoin Core BIP-360 v0.13.0 P2MR transaction & witness test vectors** (`data/bitcoin_core_p2mr_vectors.json`, 10 positive vectors covering all 8 profiles + 16 negative tamper vectors), a **standalone zero-float 512-bit C99 zero-pruning finite-grid Pareto enumerator** (`c99/reproduce_pareto.c`, reproducing all **1,438** slice-level hybrid-dominance entries / **1,435** distinct hybrid tuples on $\mathcal{G}$ under the exact message-level `SHA-256` invocation objective `(S_max - S) + ceil((B + b_z)/256) + 1` in `~1.4 s` in CI plus `--no-prune-check` bit-for-bit brute-force equivalence across all four security levels), structured zero-float JSON certificates with SHA-256 manifests (`7/7`), **five independent verification toolchains** (Lean 4.37.0, strict C99, pure-stdlib Julia, AST-verified zero-float Python 3, and zero-dependency Rust) with **45/45 adversarial negative tamper rejections** (6 Lean + 11 C99 + 12 Python + 16 shared Rust/Core), and the companion AMS LaTeX manuscript for post-quantum hash-based signatures targeting draft Bitcoin **BIP-360 Pay-to-Merkle-Root (`P2MR`, `bc1z`)**.

0. **Universal `ieCountHybrid = dpCount` Continuity, Stars-and-Bars Lower Bound, Fast-Verify Breakthroughs & Live `bitcoind v30.5` Benchmarks (`v1.5.1`–`v1.6.5`):**
   - **Universal Pure-Kernel Continuity (`BtcPQSigs/WotsCExactDP.lean`):** Proves structurally via commuting `prefixSum` and `(1 - x^w)` difference operators that `ieCountHybrid w1 l1 w2 l2 S = dpCount (replicate l1 w1 ++ replicate l2 w2) S = countValidSum (replicate l1 w1 ++ replicate l2 w2) S` for **all** `w1 ≥ 1, w2 ≥ 1, l1, l2, S` (`ieCountHybrid_eq_dpCount`, `ieCountHybrid_eq_countValidSum`, `WotsCRecord.certValid_implies_countValidSum_bounds`), with explicit `dpCount`/`countValidSum` corollaries for `0x05`, `0x06`, `0x07`, `259 B`, and all 13 flagship profiles — closing the formal chain end-to-end inside Lean 4's pure kernel.
   - **Universal Pure-Kernel Lower Bound (`BtcPQSigs/StarsAndBarsBound.lean`):** Proves structurally via coefficient domination `(1 + x + ... + x^{w_i-1}) <= (1 - x)^{-1}` that for ANY mixed-radix vector `w` of length `l` and fixed verification chain-hash budget `V = sum(w_i - 1) - S`, `N(w, S) <= C(V + l - 1, l - 1)`. Universal 128-bit `196 B` (`l = 12`) relaxed binomial lower-bound corollaries (necessary lower bounds under `2^128 <= G * N`, not claimed to be attained by finite mixed radices):
     - At `G <= 2^20`: `C(4425 + 11, 11) * 2^20 < 2^128 <= C(4426 + 11, 11) * 2^20` (universal lower bound **`V >= V_SB = 4,426`**).
     - At `G <= 2^24`: `C(3438 + 11, 11) * 2^24 < 2^128 <= C(3439 + 11, 11) * 2^24` (universal lower bound **`V >= V_SB = 3,439`**).
     - At AvilaLabs's verification budget `V = 2,060` (`l = 12`): `C(2060 + 11, 11) * 2^32 < 2^128` (proving **no** 12-chain 128-bit fixed-sum `WOTS+C` scheme can reach `V <= 2,060` with `G <= 2^32`).
   - **New Breakthrough Profiles (explicitly distinguishing domain-uniform grinding `W/N` vs. raw single-draw XOF rejection-sampling grinding `2^B/N`; Lean-certified + Rust/C99/Julia/Python + live C++ `bitcoind v30.5` `CSHA256` benchmarks):**
     - **`0x05` (`wots_128_opt_g20_196B`)**: `1626^6 * 1625^6`, `b_z = 0`, `B = 129`, `S = 15,033`, `max_sum = 19,494`, `ctr = 4 B`, **`196 B`**, **`4,461` chain hashes (`4,463` SHA-256 calls / `4,467` compressions)** (`-13.2%` vs `1024^12`'s `5,143`, within **`0.79%`** of the `V_SB = 4,426` lower bound; domain-uniform `W/N = 1,047,952.75 <= 2^20`, raw single-draw `2^129` XOF `2^129/N = 2,095,886.23 <= 2^21`; measured **`136.71 µs`** ARM64 / **`319.90 µs`** x86\_64 — `-11%` real CPU time vs `0x01`'s `153.53 µs` / `356.05 µs`; exact QROM accounting: **`61.41` tight / `57.16` conservative bits**).
     - **`259 B` fast (`wots_128_fast_259B_g12`)**: `256^16`, `b_z = 0`, `B = 128`, `S = 2,589`, `ctr = 3 B`, **`259 B`** (`850 WU / 213 vB`), **`1,491` chain hashes (`1,493` SHA-256 calls / `1,498` compressions)** at `W/N = 2^128/N = 4,079.75 <= 2^12` (zero XOF rejection overhead), measured **`46.05 µs`** (`21,717/s`) ARM64 / **`103.27 µs`** (`9,683/s`) x86\_64 (exact QROM accounting: **`61.33` tight / `58.49` conservative bits**).
     - **`0x06` (`wots_128_fast_g16_243B`)**: `371^8 * 370^7`, `b_z = 0`, `B = 129`, `S = 3,953`, `max_sum = 5,543`, `ctr = 3 B`, **`243 B`** (`832 WU / 208 vB`), **`1,590` chain hashes (`1,592` SHA-256 calls / `1,597` compressions)** (domain-uniform `W/N = 65,419.05 <= 2^16`, raw single-draw `2^129` XOF `2^129/N = 130,668.33 <= 2^17`), measured **`48.26 µs`** (`20,719/s`) ARM64 / **`119.53 µs`** (`8,366/s`) x86\_64 (exact QROM accounting: **`61.41` tight / `58.22` conservative bits**) — strictly dominates AvilaLabs `266 B / ~2,060` on **both** size (`-8.6%`) and verify (`-22.7%`)!
     - **`0x07` (`wots_128_fast_g10_258B`)**: `256^16`, `b_z = 0`, `B = 128`, `S = 2,278`, `ctr = 2 B`, **`258 B`** (`849 WU / 213 vB`), **`1,802` chain hashes (`1,804` SHA-256 calls / `1,809` compressions)** at **`W/N = 2^128/N = 1,023.25 <= 2^10`** (zero XOF rejection overhead), measured **`55.58 µs`** (`17,992/s`) ARM64 / **`135.18 µs`** (`7,397/s`) x86\_64 (exact QROM accounting: **`61.33` tight / `58.49` conservative bits**) — strictly dominates AvilaLabs on **both** size (`-3.0%`) and verify (`-12.4%`) at almost identical grinding (`1,024` vs `748`)!
   - **Live Experimental Bitcoin Core `v30.5` Branch ([`ivan-fr/bitcoin-p2mr-wotsc`](https://github.com/ivan-fr/bitcoin-p2mr-wotsc), branch `p2mr-wotsc`):** Wires all 8 profiles (`0x01`–`0x08`) into `OP_CHECKSIG_WOTSC` via 32-byte untagged + 33-byte profile-tagged public keys; `wotsc_tests` (**5/5**, validating all **10/10** positive + **16/16** negative shared vectors) + a targeted subset of **70** Bitcoin Core consensus/script regression suites (**75** targeted Boost cases total, 0 regressions), and `feature_p2mr_wotsc.py` on live `bitcoind -regtest` (**10** valid P2MR spends covering all 8 profiles mined into blocks, tamper classes rejected, exact `getrawtransaction` weight/vsize: `196 B m=0`: `785 WU / 197 vB`; `259 B fast m=0`: `850 WU / 213 vB`; `325 B XMSS m=1`: `948 WU / 237 vB`; 33-byte tagged `0x05`–`0x07` at `786`/`833`/`850 WU`, plus live **10/10** confirmed-witness cross-verification in CI against `rust_verifier` `verify-witness`).

1. **Official BIP-341 / BIP-350 / BIP-360 Conformance, Draft BIP & End-to-End Bitcoin Core P2MR Vectors (`OP_CHECKSIG_WOTSC`, `0xbc`):**
   - Implements and proves full 1/3/5/9-byte canonical Bitcoin `CompactSize` (including pure-kernel rejection of non-minimal encodings `compactSize_nonminimal_rejected`), official BIP-341/BIP-360 `TapLeaf` & `TapBranch` tagged hashing (`tapBranchHash_comm`), BIP-341 script-path `TapSighash`, P2MR `scriptPubKey` (`0x52 0x20 <32B root>`), and BIP-350 Bech32m (`bc1z`, witness version 2) across Lean 4, C99, Julia, Python, and zero-dependency Rust.
   - Specifies [`bip/bip-p2mr-wotsc.md`](./bip/bip-p2mr-wotsc.md) (both 32-byte untagged and 33-byte profile-tagged public keys across `0x01`–`0x08`) and validates all **10** end-to-end signed 1-in, 2-out Bitcoin Core BIP-360 P2MR transaction & witness vectors covering **all 8 profiles** (`0x01` `m=0`/`m=1`, `0x02`, `0x03`, `0x04` XMSS, `0x08` `259 B` fast `m=0`/`m=1`, and 33-byte tagged `0x05`/`0x06`/`0x07`) plus **16** negative tamper vectors in [`data/bitcoin_core_p2mr_vectors.json`](./data/bitcoin_core_p2mr_vectors.json) bit-for-bit across Bitcoin Core C++, Rust, C99, and Python (with pure-kernel `bc1z`/`TapLeaf`/`TapBranch` verification in Lean 4).
   - Complementary to [`ProofOfKeags/btc-verified`](https://github.com/ProofOfKeags/btc-verified) (which formalizes Bitcoin's base serialization, SHA-256/Merkle, transactions, and mainnet block validation in Lean 4 + Mathlib), this zero-Mathlib library targets post-quantum hash-based signatures, exact Pareto frontiers, BIP-360 P2MR, and Quantum EUF-CMA reductions.

2. **Exact-XOF Mixed-Radix `WOTS+C` & Finite-Grid Hybrid-Dominance Enumeration (1,438 Slice-Level Entries / 1,435 Distinct Tuples):**
   - Universally proves in Lean 4: (a) mixed-radix fixed-sum antichain chain-extension immunity (`fixedSum_antichain`), (b) exact verifier-cost conservation (`asymmetric_sum_verify_cost`) and exact message-level `SHA-256` invocation counting both as a cost-model identity (`verifyWotsC_sha256_invocations_exact`) and directly over a call-counting instrumented execution proved functionally identical to `verifyWotsC` (`verifyWotsCCounted_fst_eq_verifyWotsC`, `verifyWotsCCounted_snd_exact_of_accept`: `(S_max - S) + ceil((B + b_z)/256) + 1`), (c) exact generating-function DP specification (`dpCount_eq_countValidSum`), and (d) exact deterministic bijection (`decodeDigestXOF_iff`) of a counter-mode `SHA-256` XOF digest decoder over `{0, ..., 2^(B + b_z) - 1}` (`B = bitLength(prod(w_i) - 1)`), yielding exact uniformity and exact expected grinding trials `E_exact = 2^(B + b_z) / N(w, S)` *under an idealized uniform random oracle* (cryptographic uniformity of concrete `SHA-256` outputs is a standard cryptographic assumption external to Lean 4).
   - Over an explicitly declared finite discrete search box $\mathcal{G}$ with **zero premature pruning** (`W_128 = {4,8,12,16,24,32,48,64,96,128,192,256,384,512,1024}`, `W_{160,192,256} = W_128 ∩ [4,256]`, uniform `l ∈ [l_min(w), l_0(w) + 4]` verified invariant up to `+12`, two-radix pairs `w2 < w1 ≤ 2*w2` across ALL `l ∈ [l_min(w1), l_0(w2)]` and ALL splits `1 ≤ l1 ≤ l - 1`, `b_z ∈ {0..12}`, `S ∈ [0, max_s]`, `c ∈ {2,3,4}`, `G ∈ {2^8..2^24}`) under the exact message-level `SHA-256` invocation objective `(S_max - S) + ceil((B + b_z)/256) + 1`, `c99/reproduce_pareto.c` (external to Lean 4, verified bit-for-bit across all 4 security levels by `--no-prune-check` over all `1,586` combined frontier points) exhaustively enumerates **1,438 slice-level hybrid-dominance entries** across 20 $(\lambda, G)$ slices (**1,435 distinct hybrid tuples**, as three `c = 3` counter-bound 128-bit tuples recur at `G = 2^20` and `G = 2^24`; `268` at `128/64`-bit, `308` at `160/80`-bit, `371` at `192/96`-bit, `491` at `256/128`-bit; optimizing raw 64-byte compression blocks yields `1,407` entries) bit-for-bit against `data/wotsc_hybrid_pareto_certified.json`. Relative to uniform baselines in $\mathcal{G}$, hybrids cut verifier `OP_SHA256` calls by **-27.9%** at `402 B` (`G ≤ 2^8`, `523 -> 377`), **-43.7%** at `227 B` (`G ≤ 2^12`, `5,660 -> 3,188`), and **-8.8%** at `466 B` (`G ≤ 2^8`, `284 -> 259`); against *all unrestricted integer uniform radices* $w \ge 2$, zero-rejection power-of-two hybrids still achieve strict reductions of **-5.3%** at `402 B` (`398 -> 377`) and **-2.6%** at `227 B` (`3,273 -> 3,188`), while at `323 B` unrestricted uniform `87^20` (`607` ops) slightly beats the $\mathcal{G}$-optimal hybrid `128^8·64^12` (`609` ops). *Global optimality outside $\mathcal{G}$ is not claimed.*
   - Certified 1-time `WOTS+C` records (classical / generic Grover quantum security): **`196 B`** (`128/64`-bit, `G ≤ 2^20`), **`211 B`** (`128/64`-bit, `b_z = 0`, hybrid, `G ≤ 2^12`), **`243 B`** (`128/64`-bit strict antichain `|A_S| ≥ 2^128`, `B = 140`, `b_z = 0`), **`338 B`** (`128/64`-bit power-of-two hybrid `128×2 + 64×19`, `G ≤ 2^8`), **`383 B`** (`160/80`-bit), **`555 B`** (`192/96`-bit), and **`996 B`** (`256/128`-bit, sub-1 KB).

3. **Exact Rational / Dyadic-Envelope Stateless `BTC-SLH-DSA-C` Certification & `SHRINCS` (BIP-363) Comparison:**
   - Universally proves soundness of directed-rounding dyadic repeated squaring (`dyadicPow2Upper_sound`), Bernoulli's inequality (`bernoulli_nat_lower`), finite geometric tail bounds (`geometric_tail_bound`), and the complete end-to-end `FORS+C` checker (`certifyForsC_sound`: `certifyForsC ... = true → forsCExactProb ... ≤ 2^(-λ)`) in Lean 4.
   - Certifies all 4 NIST FIPS 205 Table 2 baselines (`128s`, `128f`, `192s`, `256s`) and 22 stateless `BTC-SLH-DSA-C` profiles (`4,912 B` / `4,204 B` at `q = 2^64`, `3,352 B` / `3,036 B` at `q = 2^32`, `2,822 B` / `2,568 B` at `q = 2^20` for `128/64`-bit classical/quantum security, plus `192/96`-bit and `256/128`-bit profiles), benchmarked transparently alongside `SPHINCS+C`, ePrint 2025/2203 (`PORS+FP`), draft **BIP-363 v0.2.0 `SHRINCS`** (`bitcoin/bips` PR #2407 / `SHRINCS/shrincs-bip`, assigned Dec. 2026: **`48 B` PK**, **`548–4,615 B` stateful FXMSS** with `255–509` verify compressions superseding the August 2026 `324 B` draft, and **`5,777 B` stateless SLH-DSA** at `q = 2^40` with `467–2,792` verify compressions), and **AvilaLabs `P2QOP`** (`AvilaLabs/qop`: `266 B` one-time `16×256` WOTS+C W-leaf with `~748` avg grinding trials, `~2,060` verify compressions, `66.00 vB` Schnorr E-path, `41.75 vB` follower inputs, and an experimental Bitcoin Core branch).

4. **Formal Proof of the BIP-360 Witness-Economics Inversion (Idealized Homogeneous 4 MWU Model):**
   - Under an **idealized homogeneous 4,000,000 WU block-weight model** of 1-in, 2-out draft BIP-360 `P2MR` (`m = 0`, `128/64`-bit classical/quantum parameters; not live Bitcoin Core validation benchmarks), witness-embedded public keys penalize lattice schemes (`ML-DSA-44`: `1,074 vB` / `931 tx/block`; `FALCON-512`: `532 vB` / `1,881 tx/block`) relative to 32-byte hash-based keys:
     - Stateless `BTC-SLH-DSA-C-128` (`q = 2^32`, `3,352 B`): **`986 vB` / `1,014 tx/block`** (strictly beats `ML-DSA-44`).
     - Stateless `BTC-SLH-DSA-C-128` (`q = 2^20`, `2,822 B` / `2,568 B`): **`854 vB` (`1,171 tx/block`, `+25.8%`)** and **`790 vB` (`1,266 tx/block`, `+36.0%`)** over `ML-DSA-44`.
     - Stateful `XMSS-WOTS+C` (`q = 256`, `325 B`): **`229 vB` / `4,366 tx/block`** (`2.32×` `FALCON-512`, and **`+26.1%`** over current BIP-363 `SHRINCS`'s `548 B` stateful minimum + `48 B` PK at `289 vB` / `3,463 tx/block`, though SHRINCS uses smaller `w = 16` chains for lower verify ops/byte and includes a built-in `5,777 B` stateless fallback).
     - Single-use UTXO `WOTS+C` (`196 B`): **`197 vB` / `5,095 tx/block`** (**78.5%** of current P2TR Schnorr, **`2.71×`** `FALCON-512`, and **26.3% smaller** raw signature than AvilaLabs `P2QOP`'s `266 B` W-leaf at `215 vB` / `4,667 tx/block` unified P2MR equivalent — noting explicitly that `P2QOP` uses much lighter `~748`-trial grinding, lower `2,060`-op verification, native witness-v3 `126.25 vB` W inputs with `41.75 vB` same-address followers, a `66.00 vB` Schnorr E-path, and dated recovery).

5. **Deterministic Structural Witness Extraction & Stylized Bit-Exact ROM/QROM Accounting (All 46 Profiles):**
   - In `BtcPQSigs/QuantumEUFCMA.lean` (zero custom Lean `axiom`s), proves deterministic 1-time `WOTS+C` forgery-to-hash-break witness extraction directly over executable `P2MRVerifier.verifyWotsC` (including distinct-input `WOTSC_PK` byte-string collisions `tipsStar.flatten ≠ tips1.flatten` with full decoded-digit and evaluated-tip bindings: `antichain_exists_strict_backward_chain`, `chain_backward_step_implies_collision_or_preimage`, `wotsc_forgery_implies_hash_break`), proves BIP-341/360 `TapBranch` same-path collision (`tapbranch_same_path_implies_collision`) and equal-length sibling-merge/collision dichotomy (`merkle_diff_leaf_implies_tapbranch_collision`), proves pairwise-disjoint abstract fixed-index positional Merkle+`WOTS+C` and `d`-layer hypertree structural dichotomies parameterized by an abstract node hash `H` and retaining all supplied root, layer, leaf-key, transcript, and query parameters (`merkle_positional_diff_leaf_implies_collision`, `xmss_p2mr_forgery_implies_break`, `xmss_break_queried_implies_wots_break`, `hypertree_forgery_implies_break`, `hypertree_break_zero_layers_implies_bottom_eq`, `hypertree_break_distinct_bottom_implies_highest_divergent_layer`, directly equating `forgedRoot 0 = honestRoot 0` in `forsInstanceMatch` and isolating the unique highest divergent layer `layer < d`, while keeping concrete `XMSS_LEAF`/`FORS+C` verification external), proves non-vacuity (`classicalROMModel_nonvacuous`, `quantumQROMModel_nonvacuous`) and symbolic `RatQ` advantage telescoping / work-factor scaling (tight and conservative) over externally supplied hop and ROM/QROM query-bound hypotheses, and certifies exact `0.01`-bit security levels across all **46 profiles** under a declared stylized per-primitive coefficient model (`mTight` unit weight vs. `mCons` conservative `w_max - 1` chain-hybrid weight). Full probabilistic/QROM adversary semantics and compressed-oracle proofs remain external cryptographic theory.
   - Under this declared accounting model at `128/64`-bit nominal security, all profiles achieve **`61.00–61.50` tight QROM model bits** (matching NIST FIPS 205 `128s` at `61.20` bits; `2.50–3.00` bits constant QROM overhead) and **`57.16–61.50` conservative chain-hybrid QROM model bits** (quantifying the exact `½ log2(w_max)` tradeoff from `w = 16..64` through `w = 371`, `w = 1024`, and `0x05`'s `w = 1626`).

---

## Formal Security Boundary & Bitcoin Deployment Caveats

- **What Lean 4 formally proves:** (a) universal mixed-radix fixed-sum antichain chain-extension immunity, (b) universal generating-function DP cardinality (`dpCount_eq_countValidSum`), universal inclusion-exclusion-to-DP equivalence (`ieCountHybrid_eq_dpCount` / `ieCountHybrid_eq_countValidSum`), universal stars-and-bars lower bounds, and eight concrete pairwise hybrid-vs-uniform separation theorems (whereas the full 1,438-entry finite-grid enumeration over $\mathcal{G}$ is computed and brute-force-verified in standalone C99 and per-point validity-checked in Julia/Python, not proved exhaustive inside Lean 4), (c) exact zero-float rational `FORS+C` $r$-forgery upper-bound inequalities (with proved dyadic, Bernoulli, and geometric-tail soundness), (d) exact BIP-341/BIP-350/BIP-360 `TapLeaf`/`TapBranch`/`CompactSize`/`bc1z` hashing, exact deterministic XOF bijection (`decodeDigestXOF_iff`), exact message-level `SHA-256` invocation counting (`verifyWotsC_sha256_invocations_exact`), and verifier completeness, (e) exact BIP-141/BIP-360 idealized homogeneous 4 MWU weight/throughput accounting, and (f) deterministic point-wise forgery-to-hash-break witness extraction along fixed leaf-index paths, non-vacuous symbolic `RatQ` advantage telescoping and work-factor arithmetic, and exact `0.01`-bit accounting across all 46 profiles under a declared stylized coefficient model.
- **What remains external cryptographic / consensus assumptions:** Lean 4 does **not** formalize probabilistic/quantum adversary semantics, oracle reprogramming, Zhandry compressed-oracle proofs, or a machine-checked bridge from Layer A's deterministic witnesses to probabilistic EUF-CMA advantage; those probabilistic game-hopping reductions, concrete multi-target and fixed-sum message-grinding constants, cryptographic uniformity/pseudorandomness of concrete `SHA-256` outputs, and Bitcoin consensus opcode standardization remain external assumptions grounded in the hash-based signature literature (Hülsing–Rijneveld–Song *PKC 2016*, Bernstein et al. *CCS 2019*, Zhandry *CRYPTO 2019*, NIST FIPS 205, `SPHINCS+C`). Nominal classical security levels (`128/160/192/256`-bit) correspond to `64/80/96/128`-bit nominal generic Grover quantum security, with exact certified model bit levels documented in `data/quantum_euf_cma_accounting.json`.
- **Bitcoin consensus & operational caveats:**
  - BIP-360 is a draft proposal and does **not** define a post-quantum signature opcode.
  - Current Tapscript enforces `MAX_SCRIPT_ELEMENT_SIZE = 520` bytes (a consensus change is required for `> 520 B` signatures; our compact 1-time `WOTS+C ≤ 383 B` and `XMSS-WOTS+C` `q ≤ 256` at `325 B` already fit within `520 B`).
  - One-time and stateful UTXO keys require strict RBF and wallet-backup state discipline (use `q = 4..256` `XMSS-WOTS+C`, a `SHRINCS`-style stateless recovery path, or stateless `BTC-SLH-DSA-C` whenever RBF or backup restores are required).
  - `BTC-SLH-DSA-C` profiles are research parameter proposals (**not** NIST-approved FIPS 205 standards), and this repository is a research artifact **not audited for securing live bitcoin funds**.

---

## Repository Structure

```text
.
├── BtcPQSigs.lean                    # Root Lean 4.37.0 library import
├── BtcPQSigs/
│   ├── Sha256.lean                   # FIPS 180-4 SHA-256 + CompactSize + BIP-341/360 TapLeaf/TapBranch + BIP-350 bc1z
│   ├── WotsCAntichain.lean           # Universal mixed-radix antichain & asymmetric-sum conservation
│   ├── WotsCExactDP.lean             # Universal DP spec, universal ieCountHybrid=dpCount proof + 17 flagship & 8 hybrid-dominance proofs
│   ├── StarsAndBarsBound.lean        # Universal stars-and-bars bound N(w,S) <= C(V+l-1,l-1) & 128-bit 196B impossibility proofs
│   ├── ForsCRationalBound.lean       # Universal dyadic/tail & end-to-end certifyForsC_sound + 4 FIPS 205 & 22 SLH-DSA-C proofs
│   ├── Bip360Economics.lean          # Exact BIP-141/BIP-360 weight, SHRINCS (548B/48B), P2QOP, fast-verify & 6 Inversion proofs
│   ├── P2MRVerifier.lean             # Universal exact-XOF bijection, BIP-360 v0.13.0 control-block (0xc1/0xfb) & Bitcoin Core vectors, 6 tamper proofs
│   ├── QuantumEUFCMA.lean            # Deterministic 1-time WOTS+C/TapBranch extraction, abstract Merkle/hypertree dichotomies & 46-profile accounting
│   ├── Main.lean                     # 7 master synthesis theorems
│   └── Audit.lean                    # #print axioms audit across ALL 265/265 public theorems (100% coverage enforced in CI)
├── bip/
│   └── bip-p2mr-wotsc.md             # Draft BIP: OP_CHECKSIG_WOTSC (0xbc) over BIP-360 P2MR (196B/211B/243B/325B)
├── rust_verifier/                    # Chain 5: Zero-dependency, #![forbid(unsafe_code)] Rust reference verifier & CLI
│   ├── Cargo.toml                    # Empty [dependencies] (zero external crates)
│   └── src/
│       ├── lib.rs                    # SHA-256, TapLeaf/TapBranch/TapSighash, CompactSize, Bech32m, 32B/33B tagged WOTS+C, XMSS & P2MR verifier
│       └── main.rs                   # CLI (`verify-vectors`, `verify-witness`) validating all Bitcoin Core P2MR & economics vectors
├── data/
│   ├── bitcoin_core_p2mr_vectors.json # 10 end-to-end Bitcoin Core BIP-360 P2MR vectors (all 8 profiles 0x01-0x08) + 16 negative vectors
│   ├── quantum_euf_cma_accounting.json # Exact 0.01-bit Classical ROM & Quantum QROM security ledger across all 46 profiles
│   ├── wotsc_hybrid_pareto_certified.json # All 1,438 zero-pruning exhaustively reproduced hybrid-dominance Pareto points (1,435 distinct)
│   ├── wotsc_hybrid_records.json     # Exact BigInt DP records, 8 dominance pairs, exact-XOF Pareto frontier curves
│   ├── slhdsa_c_stateless_records.json # Stateless BTC-SLH-DSA-C, stateful XMSS, FIPS 205 & current SHRINCS BIP-363 baselines
│   ├── bip360_economics.json         # Exact integer BIP-141/BIP-360 idealized 4 MWU tables (21 schemes incl. SHRINCS 548B & P2QOP 266B)
│   ├── p2mr_test_vectors.json        # 5 CAVP + 2 BIP-350 + 3 BIP-341/360 interop + 5 live exact-XOF P2MR vectors
│   └── SHA256SUMS                    # Cryptographic SHA-256 manifest of all 7 data certificates
├── c99/
│   ├── verify_btc_pq_sigs.c          # Chain 2: Strict C99 (-Werror) verifier, Bitcoin Core vectors, 3,328-bit QROM & 11-case tamper suite
│   └── reproduce_pareto.c            # Chain 2: Standalone zero-float 512-bit C99 1,438-point reproducer + --no-prune-check
├── julia/verify_btc_pq_lean.jl       # Chain 3: Pure-stdlib Julia BigInt/Rational direct-Lean, 46 QROM & 1,438-Pareto verifier
├── python/
│   ├── verify_btc_pq_json.py         # Chain 4: Strictly zero-float AST-checked sync, Bitcoin Core vectors, 46 QROM, 1,438-Pareto & --check-paper
│   └── test_python_negative.py       # Chain 4: 12-case adversarial negative tamper suite
├── paper/
│   ├── Bitcoin_PQ_Sigs_Lean4.tex     # Publication-grade AMS LaTeX manuscript (v1.6.5)
│   ├── Bitcoin_PQ_Sigs_Lean4.pdf     # Compiled PDF (0 warnings, 0 overfull hboxes)
│   ├── fig_wotsc_hybrid_pareto.pdf   # Figure 1 (Exact-XOF WOTS+C Pareto frontier & 1,438 zero-pruning counts)
│   ├── fig_slhdsa_c_stateless_pareto.pdf # Figure 2 (Stateless BTC-SLH-DSA-C vs. FIPS 205, PORS+FP & SHRINCS q=2^40)
│   ├── fig_bip360_block_throughput.pdf   # Figure 3 (Idealized 4 MWU BIP-360 Witness-Economics Inversion incl. SHRINCS 548B & P2QOP)
│   └── fig_euf_cma_security_accounting.pdf # Figure 4 (Stylized QROM Tight vs. Conservative Chain-Hybrid Accounting)
├── lean-toolchain                    # leanprover/lean4:v4.37.0
├── lakefile.toml                     # Zero external dependencies (zero Mathlib, v1.6.5)
└── .github/workflows/ci.yml          # 6-job automated CI verification pipeline
```

---

## Independent Local Reproduction

Run all five independent verification chains from the repository root:

```bash
# Chain 1: Pure-Kernel Lean 4.37.0 Build & 265/265 (100%) Axiom Audit
lake build
lake env lean BtcPQSigs/Audit.lean

# Chain 2: Strict C99 (-Werror) Verifier (Bitcoin Core P2MR + 46 QROM + 11/11 Tamper) + Standalone 1,438-Point Pareto Reproducer
cc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_btc_pq_sigs.c -o c99/verify_btc_pq_sigs
./c99/verify_btc_pq_sigs
cc -std=c99 -O2 -Wall -Wextra -Werror c99/reproduce_pareto.c -o c99/reproduce_pareto
./c99/reproduce_pareto --verify data/wotsc_hybrid_pareto_certified.json
./c99/reproduce_pareto --no-prune-check

# Chain 3: Pure-Stdlib Julia Exact BigInt/Rational Direct-Lean, 46 QROM & 1,438-Point Pareto Verifier
julia julia/verify_btc_pq_lean.jl

# Chain 4: Strictly Zero-Float Python Sync, AST Audit, Bitcoin Core P2MR, 46 QROM, 1,438-Pareto, --check-paper & 12/12 Tamper Suite
python3 python/verify_btc_pq_json.py --ast-zero-float --check-paper
python3 python/test_python_negative.py

# Chain 5: Zero-Dependency Rust Reference Verifier (Unit/Tamper Tests + Bitcoin Core P2MR Vector Validation)
RUSTFLAGS="-D warnings" cargo test --release --manifest-path rust_verifier/Cargo.toml
RUSTFLAGS="-D warnings" cargo run --release --manifest-path rust_verifier/Cargo.toml -- verify-vectors
```

---

## Acknowledgments

We warmly thank the [`hexagonmath.org`](https://hexagonmath.org) moderation team for their thorough, constructive technical and editorial feedback during preprint review, which helped sharpen the finite-grid Pareto specification, draft BIP-363 `SHRINCS` comparison, draft BIP-360 v0.13.0 conformance, stars-and-bars bound wording, and full input-binding witness formalization in `BtcPQSigs/QuantumEUFCMA.lean`.

---

## Citation

If you use this formalization, parameter certificates, or BIP-360 economics analysis, please cite:

```bibtex
@misc{besevic2026btcpqsigs,
  author       = {Be{\v{s}}evi{\'c}, Ivan},
  title        = {Pure-Kernel Lean 4 Certification and Exact Finite-Grid Pareto Analysis of Hash-Based Post-Quantum Signatures for Bitcoin BIP-360},
  year         = {2026},
  howpublished = {Preprint and Lean 4.37.0 formalization, v1.6.5},
  note         = {Independent Researcher, ORCID: 0009-0004-4124-1465}
}
```
