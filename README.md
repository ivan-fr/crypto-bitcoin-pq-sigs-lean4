# Pure-Kernel Lean 4 Certification and Exact Pareto-Optimal Hash-Based Post-Quantum Signatures for Bitcoin BIP-360

[![Author](https://img.shields.io/badge/Author-Ivan%20Be%C5%A1evi%C4%87-blue.svg)](https://orcid.org/0009-0004-4124-1465)
[![Affiliation](https://img.shields.io/badge/Affiliation-Independent%20Researcher-informational.svg)]()
[![Lean 4](https://img.shields.io/badge/Lean-4.37.0%20(Zero%20Mathlib)-blueviolet.svg)](./lean-toolchain)
[![Audited Theorems](https://img.shields.io/badge/Audited%20Theorems-123%20Pure--Kernel-brightgreen.svg)](./BtcPQSigs/Audit.lean)
[![Version](https://img.shields.io/badge/Version-v1.1.0-orange.svg)](./CITATION.cff)
[![License](https://img.shields.io/badge/License-MIT-green.svg)](./LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID [`0009-0004-4124-1465`](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)  
**Manuscript:** [`paper/Bitcoin_PQ_Sigs_Lean4.pdf`](./paper/Bitcoin_PQ_Sigs_Lean4.pdf) ([LaTeX source](./paper/Bitcoin_PQ_Sigs_Lean4.tex))

---

## Overview & Key Verified Results (`v1.1.0`)

This repository contains the complete, self-contained **pure-kernel Lean 4.37.0 formalization** (zero Mathlib, zero `sorry`, zero `native_decide`, **123 audited theorems**), a **standalone zero-float C99 Pareto frontier reproducer** (`c99/reproduce_pareto.c`, reproducing all **1,434** certified hybrid-dominance Pareto points in `< 1 s` in CI), structured zero-float JSON certificates with SHA-256 manifests, **four independent zero-float verification toolchains** (Lean 4.37.0, strict C99, pure-stdlib Julia, and AST-verified Python 3) with **18/18 adversarial negative tamper rejections**, and the companion AMS LaTeX manuscript for post-quantum hash-based signatures targeting draft Bitcoin **BIP-360 Pay-to-Merkle-Root (`P2MR`, `bc1z`)**.

1. **Official BIP-341 / BIP-350 / BIP-360 Conformance (`TapLeaf`, `TapBranch`, `CompactSize`, `OP_2`, `bc1z`):**
   - Implements and proves full 1/3/5/9-byte Bitcoin `CompactSize` (`encodeCompactSize_length`, universal roundtrips, exact boundary theorems `0, 252, 253, 254, 260, 65535, 65536, 2^32-1, 2^32`), official BIP-341/BIP-360 `TapLeaf` & `TapBranch` tagged hashing (`tapBranchHash_comm`), P2MR `scriptPubKey` (`0x52 0x20 <32B root>`), and BIP-350 Bech32m (`bc1z`, witness version 2) across Lean 4, C99, Julia, and Python — verified bit-for-bit on official BIP-350 vectors, the audit root `164dd6b5e732879794980cb63f77f554abdb56f9511e1222a7c4add209971504`, a 260-byte script exercising 3-byte `CompactSize` (`0xfd 0x04 0x01`), and a live 140-bit XOF signature.

2. **Exact-XOF Mixed-Radix `WOTS+C` & 1,434 Exhaustively Reproduced Hybrid-Dominance Points:**
   - Universally proves in Lean 4: (a) mixed-radix fixed-sum antichain chain-extension immunity (`fixedSum_antichain`), (b) exact verifier-cost conservation (`asymmetric_sum_verify_cost`), (c) exact generating-function DP specification (`dpCount_eq_countValidSum`), and (d) exact bijection & uniformity (`decodeDigestXOF_iff`) of a counter-mode `SHA-256` XOF digest domain over `{0, ..., 2^(B + b_z) - 1}` (`B = bitLength(prod(w_i) - 1)`), eliminating all truncation mismatch between theory and verifier (`E_exact = 2^(B + b_z) / N(w, S)`).
   - Over a declared finite discrete radix grid (`W_128 = {4,8,12,16,24,32,48,64,96,128,192,256,384,512,1024}`, `W_{160,192,256} = W_128 ∩ [4,256]`, two-radix pairs `w2 < w1 ≤ 2*w2`, `b_z ∈ {0..12}`, `c ∈ {2,3,4}`, `G ∈ {2^8..2^24}`), `c99/reproduce_pareto.c` exhaustively certifies **1,434 strict hybrid-dominance Pareto points** (`268` at 128-bit, `309` at 160-bit, `369` at 192-bit, `488` at 256-bit) bit-for-bit against `data/wotsc_hybrid_pareto_certified.json` — cutting verifier `OP_SHA256` calls by **-27.9%** at `402 B` (`G ≤ 2^8`, `523 -> 377`) and **-43.7%** at `227 B` (`G ≤ 2^12`, `5,660 -> 3,188`) because power-of-two hybrid radices incur zero rejection-sampling overhead (`2^B = prod(w_i)`). *Global optimality over arbitrary unrestricted radix tuples is not claimed.*
   - Certified 1-time `WOTS+C` records: **`196 B`** (128-bit, `G ≤ 2^20`), **`211 B`** (`b_z = 0`, hybrid, `G ≤ 2^12`), **`243 B`** (strict antichain `|A_S| ≥ 2^128`, `B = 140`, `b_z = 0`), **`338 B`** (power-of-two hybrid `128×2 + 64×19`, `G ≤ 2^8`), **`383 B`** (160-bit), **`555 B`** (192-bit), and **`996 B`** (256-bit, sub-1 KB).

3. **Exact Rational / Dyadic-Envelope Stateless `BTC-SLH-DSA-C` Certification & `SHRINCS` (BIP-363) Comparison:**
   - Universally proves soundness of directed-rounding dyadic repeated squaring (`dyadicPow2Upper_sound`), Bernoulli's inequality (`bernoulli_nat_lower`), and finite geometric tail bounds (`geometric_tail_bound`) in Lean 4.
   - Certifies all 4 NIST FIPS 205 Table 2 baselines (`128s`, `128f`, `192s`, `256s`) and 22 stateless `BTC-SLH-DSA-C` profiles (`4,912 B` / `4,204 B` at `q = 2^64`, `3,352 B` / `3,036 B` at `q = 2^32`, `2,822 B` / `2,568 B` at `q = 2^20`, plus 192-bit and 256-bit profiles), benchmarked transparently alongside `SPHINCS+C`, ePrint 2025/2203 (`PORS+FP`), and draft **BIP-363 `SHRINCS`** (`324 B` initial stateful / `5,777 B` stateless fallback).

4. **Formal Proof of the BIP-360 Witness-Economics Inversion:**
   - Under BIP-360 `P2MR` (1-in 2-out, 4,000,000 WU block, `m = 0`), witness-embedded public keys penalize lattice schemes (`ML-DSA-44`: `1,074 vB` / `931 tx/block`; `FALCON-512`: `532 vB` / `1,881 tx/block`) relative to 32-byte hash-based keys:
     - Stateless `BTC-SLH-DSA-C-128` (`q = 2^32`, `3,352 B`): **`986 vB` / `1,014 tx/block`** (strictly beats `ML-DSA-44`).
     - Stateless `BTC-SLH-DSA-C-128` (`q = 2^20`, `2,822 B` / `2,568 B`): **`854 vB` (`1,171 tx/block`, `+25.8%`)** and **`790 vB` (`1,266 tx/block`, `+36.0%`)** over `ML-DSA-44`.
     - Stateful `XMSS-WOTS+C` (`q = 256`, `325 B`): **`229 vB` / `4,366 tx/block`** (`2.32×` `FALCON-512`, matching BIP-363 `SHRINCS`'s `324 B` stateful path at `4,371 tx/block`).
     - Single-use UTXO `WOTS+C` (`196 B`): **`197 vB` / `5,095 tx/block`** (**78.5%** of current P2TR Schnorr, **`2.71×`** `FALCON-512`).

---

## Formal Security Boundary & Bitcoin Deployment Caveats

- **What Lean 4 formally proves:** (a) universal mixed-radix fixed-sum antichain chain-extension immunity, (b) exact generating-function DP cardinality and grid-scoped hybrid-vs-uniform Pareto dominance, (c) exact zero-float rational `FORS+C` $r$-forgery upper-bound inequalities (with proved dyadic, Bernoulli, and geometric-tail soundness), (d) exact BIP-341/BIP-350/BIP-360 `TapLeaf`/`TapBranch`/`CompactSize`/`bc1z` hashing, exact-XOF bijection/uniformity, and verifier completeness, and (e) exact BIP-141/BIP-360 weight/throughput accounting.
- **What relies on standard cryptographic literature:** Lean 4 does **not** formalize a full game-based EUF-CMA or QROM security reduction from `SHA-256` collision/second-preimage resistance (which follows Hülsing et al., NIST FIPS 205, and Kudinov–Nick ePrint 2025/2203).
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
│   ├── WotsCExactDP.lean             # Universal DP spec + 13 flagship & 7 hybrid-dominance proofs (exact XOF domain)
│   ├── ForsCRationalBound.lean       # Universal dyadic/tail soundness + 4 FIPS 205 & 22 SLH-DSA-C proofs
│   ├── Bip360Economics.lean          # Exact BIP-141/BIP-360 weight, SHRINCS BIP-363 & 6 Inversion proofs
│   ├── P2MRVerifier.lean             # Universal exact-XOF bijection, P2MR completeness, live vectors & 5 tamper proofs
│   ├── Main.lean                     # 5 master synthesis theorems
│   └── Audit.lean                    # #print axioms audit across all 123 core & master theorems
├── data/
│   ├── wotsc_hybrid_pareto_certified.json # All 1,434 exhaustively reproduced hybrid-dominance Pareto points
│   ├── wotsc_hybrid_records.json     # Exact BigInt DP records, 7 dominance pairs, exact-XOF Pareto frontier curves
│   ├── slhdsa_c_stateless_records.json # Stateless BTC-SLH-DSA-C, stateful XMSS, FIPS 205 & SHRINCS BIP-363 baselines
│   ├── bip360_economics.json         # Exact integer BIP-141/BIP-360 weight, vB, and tx/block tables (20 schemes)
│   ├── p2mr_test_vectors.json        # 5 CAVP + 2 BIP-350 + 3 BIP-341/360 interop + 5 live exact-XOF P2MR vectors
│   └── SHA256SUMS                    # Cryptographic SHA-256 manifest of all 5 data certificates
├── c99/
│   ├── verify_btc_pq_sigs.c          # Chain 2: Strict C99 (-Werror) verifier & 9-case tamper suite
│   └── reproduce_pareto.c            # Chain 2: Standalone zero-float C99 exhaustive 1,434-point Pareto reproducer
├── julia/verify_btc_pq_lean.jl       # Chain 3: Pure-stdlib Julia BigInt/Rational direct-Lean & 1,434-Pareto verifier
├── python/
│   ├── verify_btc_pq_json.py         # Chain 4: Strictly zero-float AST-checked sync, 1,434-Pareto & --check-paper
│   └── test_python_negative.py       # Chain 4: 9-case adversarial negative tamper suite
├── paper/
│   ├── Bitcoin_PQ_Sigs_Lean4.tex     # Publication-grade AMS LaTeX manuscript (v1.1.0)
│   ├── Bitcoin_PQ_Sigs_Lean4.pdf     # Compiled PDF (0 warnings, 0 overfull hboxes)
│   ├── fig_wotsc_hybrid_pareto.pdf   # Figure 1 (Exact-XOF WOTS+C Pareto frontier & 1,434 dominance counts)
│   ├── fig_slhdsa_c_stateless_pareto.pdf # Figure 2 (Stateless BTC-SLH-DSA-C vs. FIPS 205, PORS+FP & SHRINCS BIP-363)
│   └── fig_bip360_block_throughput.pdf   # Figure 3 (BIP-360 Witness-Economics Inversion incl. SHRINCS BIP-363)
├── lean-toolchain                    # leanprover/lean4:v4.37.0
├── lakefile.toml                     # Zero external dependencies (zero Mathlib, v1.1.0)
└── .github/workflows/ci.yml          # 5-job automated CI verification pipeline
```

---

## Independent Local Reproduction

Run all four independent zero-float verification chains from the repository root:

```bash
# Chain 1: Pure-Kernel Lean 4.37.0 Build & 123-Theorem Axiom Audit
lake build
lake env lean BtcPQSigs/Audit.lean

# Chain 2: Strict C99 (-Werror) Verifier (9/9 Tamper) + Standalone 1,434-Point Pareto Reproducer
cc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_btc_pq_sigs.c -o c99/verify_btc_pq_sigs
./c99/verify_btc_pq_sigs
cc -std=c99 -O2 -Wall -Wextra -Werror c99/reproduce_pareto.c -o c99/reproduce_pareto
./c99/reproduce_pareto --verify data/wotsc_hybrid_pareto_certified.json

# Chain 3: Pure-Stdlib Julia Exact BigInt/Rational Direct-Lean & 1,434-Point Pareto Verifier
julia julia/verify_btc_pq_lean.jl

# Chain 4: Strictly Zero-Float Python Sync, AST Audit, 1,434-Point Pareto, --check-paper & 9/9 Tamper Suite
python3 python/verify_btc_pq_json.py --ast-zero-float --check-paper
python3 python/test_python_negative.py
```

---

## Citation

If you use this formalization, parameter certificates, or BIP-360 economics analysis, please cite:

```bibtex
@misc{besevic2026btcpqsigs,
  author       = {Be{\v{s}}evi{\'c}, Ivan},
  title        = {Pure-Kernel Lean 4 Certification and Exact Pareto-Optimal Hash-Based Post-Quantum Signatures for Bitcoin BIP-360},
  year         = {2026},
  howpublished = {Preprint and Lean 4.37.0 formalization, v1.1.0},
  note         = {Independent Researcher, ORCID: 0009-0004-4124-1465}
}
```
