# Pure-Kernel Lean 4 Certification and Exact Pareto-Optimal Hash-Based Post-Quantum Signatures for Bitcoin BIP-360

[![Author](https://img.shields.io/badge/Author-Ivan%20Be%C5%A1evi%C4%87-blue.svg)](https://orcid.org/0009-0004-4124-1465)
[![Affiliation](https://img.shields.io/badge/Affiliation-Independent%20Researcher-informational.svg)]()
[![Lean 4](https://img.shields.io/badge/Lean-4.37.0%20(Zero%20Mathlib)-blueviolet.svg)](./lean-toolchain)
[![Audited Theorems](https://img.shields.io/badge/Audited%20Theorems-105%20Pure--Kernel-brightgreen.svg)](./BtcPQSigs/Audit.lean)
[![License](https://img.shields.io/badge/License-MIT-green.svg)](./LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID [`0009-0004-4124-1465`](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)  
**Manuscript:** [`paper/Bitcoin_PQ_Sigs_Lean4.pdf`](./paper/Bitcoin_PQ_Sigs_Lean4.pdf) ([LaTeX source](./paper/Bitcoin_PQ_Sigs_Lean4.tex))

---

## Overview & Key Verified Results

This repository contains the complete, self-contained **pure-kernel Lean 4.37.0 formalization** (zero Mathlib, zero `sorry`, zero `native_decide`, **105 audited theorems**), structured zero-float JSON certificates with SHA-256 manifests, **four independent zero-float verification toolchains** (Lean 4.37.0, strict C99, pure-stdlib Julia, and AST-verified Python 3) with **16/16 adversarial negative tamper rejections**, and the companion AMS LaTeX manuscript for post-quantum hash-based signatures targeting Bitcoin **BIP-360 Pay-to-Merkle-Root (`P2MR`, `bc1z`)**.

1. **Universal Mixed-Radix `WOTS+C` Antichain & 783 Strict Hybrid-Dominance Proofs:**
   - Universally proves in Lean 4 (`BtcPQSigs.WotsCAntichain.fixedSum_antichain`) that every fixed-sum slice $\mathcal{A}_S$ of a mixed-radix space $\prod_i \{0,\dots,w_i-1\}$ is a strict antichain — establishing chain-extension unforgeability for both uniform and **hybrid-radix** `WOTS+C` with zero checksum chains — together with the exact asymmetric-sum verifier cost conservation law (`asymmetric_sum_verify_cost`) and exact generating-function DP specification (`dpCount_eq_countValidSum`).
   - Exact arbitrary-precision `BigInt` DP identifies **783 Pareto points** (`141` at 128-bit, `153` at 160-bit, `201` at 192-bit, `288` at 256-bit) where hybrid-radix `WOTS+C` strictly beats every uniform-radix scheme at identical byte length and grinding budget — cutting on-chain `OP_SHA256` verification work by up to **21.6%** (`481 -> 377` ops at `402 B`, `G <= 2^8`).
   - Certified 1-time `WOTS+C` records: **`196 B`** (128-bit, `G <= 2^20`), **`211 B`** (`b_z = 0`, hybrid, `G <= 2^12`), **`243 B`** (strict antichain $|\mathcal{A}_S| \ge 2^{128}$, `b_z = 0`), **`383 B`** (160-bit), **`555 B`** (192-bit), and **`996 B`** (256-bit, sub-1 KB).

2. **Exact Rational / Dyadic-Envelope Stateless `BTC-SLH-DSA-C` Certification:**
   - Universally proves soundness of directed-rounding dyadic repeated squaring (`dyadicPow2Upper_sound`), Bernoulli's inequality (`bernoulli_nat_lower`), and finite geometric tail bounds (`geometric_tail_bound`) in Lean 4 (`BtcPQSigs/ForsCRationalBound.lean`).
   - Certifies all 4 NIST FIPS 205 Table 2 baselines (`128s`, `128f`, `192s`, `256s`) and 22 stateless `BTC-SLH-DSA-C` profiles in pure integer arithmetic:
     - Full NIST stateless ($q = 2^{64}$, 128-bit): **`4,912 B`** (`compact <= 2^24` ops, `-37.5%` vs. FIPS 205 `128s`, `-22.1%` vs. `SPHINCS+C-128s`) and **`4,204 B`** (`ultra <= 2^27` ops, `-46.5%`).
     - Bitcoin stateless wallets (128-bit): **`3,727 B` / `3,280 B`** ($q = 2^{40}$), **`3,352 B` / `3,036 B`** ($q = 2^{32}$), **`3,260 B` / `2,924 B`** ($q = 2^{30}$), and **`2,822 B` / `2,568 B`** ($q = 2^{20}$).
     - NIST Category 3 & 5 ($q = 2^{64}$): **`11,016 B` / `9,450 B`** (192-bit, `-32.1%` / `-41.8%` vs. FIPS 205 `192s`) and **`19,963 B` / `16,786 B`** (256-bit, `-33.0%` / `-43.7%` vs. FIPS 205 `256s`).

3. **Formal Proof of the BIP-360 Witness-Economics Inversion:**
   - Under BIP-360 `P2MR` (1-in 2-out, 4,000,000 WU block, `m = 0`), witness-embedded public keys penalize lattice schemes (`ML-DSA-44`: `1,312 B` PK + `2,420 B` sig = `1,074 vB` / `931 tx/block`; `FALCON-512`: `897 B` PK + `666 B` sig = `532 vB` / `1,881 tx/block`) relative to 32-byte hash-based public keys:
     - Stateless `BTC-SLH-DSA-C-128` (`q = 2^32`, `3,352 B`): **`986 vB` / `1,014 tx/block`** (strictly beats `ML-DSA-44`).
     - Stateless `BTC-SLH-DSA-C-128` (`q = 2^20`, `2,822 B` / `2,568 B`): **`854 vB` (`1,171 tx/block`, `+25.8%`)** and **`790 vB` (`1,266 tx/block`, `+36.0%`)** over `ML-DSA-44`.
     - Stateful `XMSS-WOTS+C` (`q = 256`, `325 B`): **`229 vB` / `4,366 tx/block`** (`2.32×` `FALCON-512`).
     - Single-use UTXO `WOTS+C` (`196 B`): **`197 vB` / `5,095 tx/block`** (**78.5%** of current P2TR Schnorr, **`2.71×`** `FALCON-512`).

---

## Repository Structure

```text
.
├── BtcPQSigs.lean                    # Root Lean 4.37.0 library import
├── BtcPQSigs/
│   ├── Sha256.lean                   # FIPS 180-4 SHA-256 + CAVP vectors + BIP-360 Merkle symmetry
│   ├── WotsCAntichain.lean           # Universal mixed-radix antichain & asymmetric-sum conservation
│   ├── WotsCExactDP.lean             # Universal DP specification + 13 flagship & 6 hybrid-dominance proofs
│   ├── ForsCRationalBound.lean       # Universal dyadic/tail soundness + 4 FIPS 205 & 22 SLH-DSA-C proofs
│   ├── Bip360Economics.lean          # Exact BIP-141/BIP-360 weight & 6 Witness-Economics Inversion proofs
│   ├── P2MRVerifier.lean             # Universal WOTS+C/P2MR completeness + live kernel vector & 4 tamper proofs
│   ├── Main.lean                     # 5 master synthesis theorems
│   └── Audit.lean                    # #print axioms audit across all 105 core & master theorems
├── data/
│   ├── wotsc_hybrid_records.json     # Exact BigInt DP records, 6 dominance pairs, Pareto frontier curves
│   ├── slhdsa_c_stateless_records.json # Stateless BTC-SLH-DSA-C, stateful XMSS, FIPS 205 & literature baselines
│   ├── bip360_economics.json         # Exact integer BIP-141/BIP-360 weight, vB, and tx/block tables
│   ├── p2mr_test_vectors.json        # 5 NIST CAVP SHA-256 + 4 live signed WOTS+C + 2-leaf P2MR vectors
│   └── SHA256SUMS                    # Cryptographic SHA-256 manifest of all data certificates
├── c99/verify_btc_pq_sigs.c          # Chain 2: Strict C99 (-Werror) verifier & 8-case tamper suite
├── julia/verify_btc_pq_lean.jl       # Chain 3: Pure-stdlib Julia BigInt/Rational direct-Lean verifier
├── python/
│   ├── verify_btc_pq_json.py         # Chain 4: Strictly zero-float AST-checked sync & --check-paper verifier
│   └── test_python_negative.py       # Chain 4: 8-case adversarial negative tamper suite
├── paper/
│   ├── Bitcoin_PQ_Sigs_Lean4.tex     # Publication-grade AMS LaTeX manuscript
│   ├── Bitcoin_PQ_Sigs_Lean4.pdf     # Compiled 9-page PDF (0 warnings, 0 overfull hboxes)
│   ├── fig_wotsc_hybrid_pareto.pdf   # Quantitative Figure 1 (WOTS+C Pareto frontier & 783 dominance counts)
│   ├── fig_slhdsa_c_stateless_pareto.pdf # Quantitative Figure 2 (Stateless BTC-SLH-DSA-C frontier)
│   └── fig_bip360_block_throughput.pdf   # Quantitative Figure 3 (BIP-360 Witness-Economics Inversion)
├── lean-toolchain                    # leanprover/lean4:v4.37.0
├── lakefile.toml                     # Zero external dependencies (zero Mathlib)
└── .github/workflows/ci.yml          # 5-job automated CI verification pipeline
```

---

## Independent Local Reproduction

Run all four independent zero-float verification chains from the repository root:

```bash
# Chain 1: Pure-Kernel Lean 4.37.0 Build & 105-Theorem Axiom Audit
lake build
lake env lean BtcPQSigs/Audit.lean

# Chain 2: Strict C99 (-Werror) Verifier + 8/8 Adversarial Tamper Suite
cc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_btc_pq_sigs.c -o c99/verify_btc_pq_sigs
./c99/verify_btc_pq_sigs

# Chain 3: Pure-Stdlib Julia Exact BigInt/Rational Direct-Lean Verifier
julia julia/verify_btc_pq_lean.jl

# Chain 4: Strictly Zero-Float Python Sync, AST Audit, --check-paper & 8/8 Tamper Suite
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
  howpublished = {Preprint and Lean 4.37.0 formalization, v1.0.0},
  note         = {Independent Researcher, ORCID: 0009-0004-4124-1465}
}
```
