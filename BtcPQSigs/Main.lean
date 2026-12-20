import BtcPQSigs.Sha256
import BtcPQSigs.WotsCAntichain
import BtcPQSigs.WotsCExactDP
import BtcPQSigs.StarsAndBarsBound
import BtcPQSigs.ForsCRationalBound
import BtcPQSigs.Bip360Economics
import BtcPQSigs.P2MRVerifier
import BtcPQSigs.QuantumEUFCMA

/-!
# Master Synthesis Theorems for `crypto-bitcoin-pq-sigs-lean4` (`v1.6.4`)

Aggregates all core mathematical, cryptographic, combinatorial, information-theoretic
stars-and-bars impossibility, BIP-341/BIP-350/BIP-360 conformance, exact-XOF uniformity,
deterministic structural forgery witness extraction, symbolic QROM/ROM security accounting,
and Bitcoin witness-economics theorems into unified master certification theorems verified
solely by Lean 4.37.0's pure kernel (`[propext, Classical.choice, Quot.sound]`).
-/

namespace BtcPQSigs.Main

open BtcPQSigs.Sha256
open BtcPQSigs.WotsCAntichain
open BtcPQSigs.WotsCExactDP
open BtcPQSigs.StarsAndBarsBound
open BtcPQSigs.ForsCRationalBound
open BtcPQSigs.Bip360Economics
open BtcPQSigs.P2MRVerifier
open BtcPQSigs.QuantumEUFCMA

/-- **Master Theorem 1 (Universal `WOTS+C` Antichain, Asymmetric-Sum & Exact-XOF Bijection Foundations)**:
Combines zero-checksum chain-extension immunity, exact verifier cost conservation,
exact generating-function DP specification, and exact XOF mixed-radix bijection for ALL mixed-radix schemes. -/
theorem master_wotsc_universal_foundations
    (ws : List Nat) (S xofBits raw : Nat) (d₁ d₂ : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w)
    (hB : prodList ws ≤ 2 ^ xofBits)
    (h1 : FixedSum ws S d₁) (h2 : FixedSum ws S d₂) (hne : d₁ ≠ d₂) :
    ¬ ComponentwiseLe d₁ d₂ ∧
    sumList (verifySteps ws d₁) = maxSum ws - S ∧
    dpCount ws S = countValidSum ws S ∧
    sumList (dpPoly ws) = prodList ws ∧
    (decodeDigestXOF raw ws xofBits S = some d₁ ↔ FixedSum ws S d₁ ∧ raw = reconstructNat d₁ ws) :=
  ⟨wotsC_no_chain_extension_forgery h1 h2 hne,
   fixedSum_verify_cost_exact h1,
   dpCount_eq_countValidSum ws S,
   sumList_dpPoly_eq_prodList ws,
   decodeDigestXOF_iff ws xofBits S raw d₁ hpos hB⟩

/-- **Master Theorem 2 (Flagship 1-Time `WOTS+C` & Hybrid Dominance Certification under Exact XOF Domain)**:
Certifies the minimum-size 128/160/192/256-bit `WOTS+C` records (`196 B`, `211 B`,
`243 B` strict antichain with `B = 140`, `338 B`, `383 B`, `555 B`, `996 B`) and the
`-27.9%` (`402 B`, `G ≤ 2^8`) and `-43.7%` (`227 B`, `G ≤ 2^12`) hybrid-over-uniform
verifier savings theorems under the exact XOF verifier domain `2^(B + b_z) ≤ 2^G * N(w, S)`. -/
theorem master_wotsc_flagship_and_dominance :
    rec_128_196B_g20.certValid = true ∧ rec_128_196B_g20.sigBytesNoR = 196 ∧
    rec_128_211B_g12.certValid = true ∧ rec_128_211B_g12.sigBytesNoR = 211 ∧
    rec_128_strict_243B_g12.certStrictAntichain = true ∧ rec_128_strict_243B_g12.sigBytesNoR = 243 ∧
    rec_128_338B_g8.certValid = true ∧ rec_128_338B_g8.sigBytesNoR = 338 ∧
    rec_160_383B_g20.certValid = true ∧ rec_160_383B_g20.sigBytesNoR = 383 ∧
    rec_192_555B_g20.certValid = true ∧ rec_192_555B_g20.sigBytesNoR = 555 ∧
    rec_256_996B_g24.certValid = true ∧ rec_256_996B_g24.sigBytesNoR = 996 ∧
    dom_402B_hybrid.verifOps + 146 = dom_402B_uniform.verifOps ∧
    dom_227B_hybrid.verifOps + 2472 = dom_227B_uniform.verifOps ∧
    dom_466B_hybrid.verifOps = 259 :=
  ⟨cert_wots_128_196B_g20.1, cert_wots_128_196B_g20.2.1,
   cert_wots_128_211B_g12.1, cert_wots_128_211B_g12.2.1,
   cert_wots_128_strict_243B_g12.1, cert_wots_128_strict_243B_g12.2.2.1,
   cert_wots_128_338B_g8.1, cert_wots_128_338B_g8.2.2.1,
   cert_wots_160_383B_g20.1, cert_wots_160_383B_g20.2.1,
   cert_wots_192_555B_g20.1, cert_wots_192_555B_g20.2.1,
   cert_wots_256_996B_g24.1, cert_wots_256_996B_g24.2.1,
   hybrid_strictly_beats_uniform_402B.2.2.2.2.2.1,
   hybrid_strictly_beats_uniform_227B.2.2.2.2.2.1,
   hybrid_strictly_beats_uniform_466B.2.2.2.2.2.1⟩

/-- **Master Theorem 3 (Stateless `BTC-SLH-DSA-C` & FIPS 205 Exact Security Certification)**:
Certifies exact byte lengths AND end-to-end exact rational `FORS+C` bounds
`forsCExactProb qLog2 h k a bFc ≤ 2^(-λ)` (via universal `certifyForsC_sound`) across
128-bit (`q = 2^64, 2^32, 2^20`), 192-bit, 256-bit, and NIST FIPS 205 baselines. -/
theorem master_slhdsa_c_certified_records :
    (slhDsaCSigBytes 16 66 8 7 16 15 2 = 4912 ∧ RatQ.le (forsCExactProb 64 66 7 16 20) (RatQ.invTwoPow 128)) ∧
    (slhDsaCSigBytes 16 71 7 7 14 12 4 = 4204 ∧ RatQ.le (forsCExactProb 64 71 7 14 24) (RatQ.invTwoPow 128)) ∧
    (slhDsaCSigBytes 16 36 4 7 15 15 2 = 3352 ∧ RatQ.le (forsCExactProb 32 36 7 15 22) (RatQ.invTwoPow 128)) ∧
    (slhDsaCSigBytes 16 22 2 7 16 17 3 = 2822 ∧ RatQ.le (forsCExactProb 20 22 7 16 20) (RatQ.invTwoPow 128)) ∧
    (slhDsaCSigBytes 16 23 2 7 15 12 4 = 2568 ∧ RatQ.le (forsCExactProb 20 23 7 15 24) (RatQ.invTwoPow 128)) ∧
    (slhDsaCSigBytes 24 65 8 13 15 23 3 = 11016 ∧ RatQ.le (forsCExactProb 64 65 13 15 18) (RatQ.invTwoPow 192)) ∧
    (slhDsaCSigBytes 32 70 9 15 16 33 3 = 19963 ∧ RatQ.le (forsCExactProb 64 70 15 16 20) (RatQ.invTwoPow 256)) ∧
    (fips205SigBytes 16 63 7 14 12 35 = 7856 ∧ RatQ.le (forsCExactProb 64 63 14 12 0) (RatQ.invTwoPow 128)) :=
  ⟨⟨cert_slh_128_q64_compact_4912B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_128_q64_compact_4912B.2⟩,
   ⟨cert_slh_128_q64_ultra_4204B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_128_q64_ultra_4204B.2⟩,
   ⟨cert_slh_128_q32_compact_3352B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_128_q32_compact_3352B.2⟩,
   ⟨cert_slh_128_q20_compact_2822B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_128_q20_compact_2822B.2⟩,
   ⟨cert_slh_128_q20_ultra_2568B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_128_q20_ultra_2568B.2⟩,
   ⟨cert_slh_192_q64_compact_11016B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_192_q64_compact_11016B.2⟩,
   ⟨cert_slh_256_q64_compact_19963B.1, certifyForsC_sound _ _ _ _ _ _ _ cert_slh_256_q64_compact_19963B.2⟩,
   ⟨cert_fips205_128s.1, certifyForsC_sound _ _ _ _ _ _ _ cert_fips205_128s.2⟩⟩

/-- **Master Theorem 4 (BIP-360 Witness-Economics Inversion & SHRINCS BIP-363 Comparison)**:
Proves that under BIP-360 P2MR, pure-SHA-256 hash-based signatures outperform
lattice `ML-DSA-44` (`q = 2^32` and `q = 2^20`) and `FALCON-512` (`XMSS-WOTS+C`
and 1-time `WOTS+C`) on Bitcoin 4 MWU block throughput, alongside exact BIP-363 SHRINCS baselines! -/
theorem master_bip360_witness_inversion :
    txPerBlock wu_ours_q32_comp > txPerBlock wu_mldsa44 ∧
    txPerBlock wu_ours_q20_comp * 1000 > 1257 * txPerBlock wu_mldsa44 ∧
    txPerBlock wu_ours_q20_ultra * 1000 > 1359 * txPerBlock wu_mldsa44 ∧
    txPerBlock wu_ours_xmss_q256 * 100 > 232 * txPerBlock wu_falcon512 ∧
    txPerBlock wu_ours_wots_utxo * 1000 > 784 * txPerBlock wu_p2tr ∧
    txPerBlock wu_ours_wots_utxo * 100 > 270 * txPerBlock wu_falcon512 ∧
    txPerBlock wu_shrincs_stateless = 626 ∧
    txPerBlock wu_shrincs_stateful = 3463 ∧
    txPerBlock wu_avilalabs_p2qop = 4667 ∧
    txPerBlock wu_ours_wots_utxo > txPerBlock wu_avilalabs_p2qop :=
  ⟨btc_slhdsa_c_q32_beats_mldsa44.2.2.2,
   btc_slhdsa_c_q20_beats_mldsa44_by_over_25pct.2.2,
   btc_slhdsa_c_q20_ultra_beats_mldsa44_by_36pct.2.2,
   xmss_wotsc_q256_beats_falcon512_by_over_2x.2.2,
   wotsc_onetime_reaches_78pct_p2tr_and_beats_falcon512.2.2.1,
   wotsc_onetime_reaches_78pct_p2tr_and_beats_falcon512.2.2.2,
   baseline_shrincs_bip363_exact.2.2.1,
   baseline_shrincs_bip363_exact.2.2.2.2.2,
   baseline_avilalabs_p2qop_exact.2.2.1,
   baseline_avilalabs_p2qop_exact.2.2.2⟩

/-- **Master Theorem 5 (End-to-End Official BIP-341/BIP-350/BIP-360 v0.13.0 & Exact-XOF Verification)**:
Unifies official `TapLeaf`/`TapBranch`/`CompactSize`/`bc1z`, BIP-360 v0.13.0 mandatory control-byte
LSB `c[0] & 1 == 1` (`0xc1`/`0xfb`), live exact-XOF hybrid `WOTS+C` + 2-leaf P2MR verification,
official `bitcoin/bips` `p2mr_construction.json` test vectors, 260-byte long-script 3-byte
`CompactSize` verification, and 6/6 pure-kernel negative tamper rejection proofs (including rejecting
zero-parity control bytes `0xc0`/`0xfa`). -/
theorem master_sha256_and_p2mr_e2e :
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot vecSighash vecCtr vecChains = true ∧
    verifyP2MRControlBlock vecP2MRRoot 0xc1 vecLeaf0Script [vecLeaf1Hash] = true ∧
    verifyP2MRControlBlock bip360SingleLeafRoot 0xc1 bip360SingleLeafScript [] = true ∧
    verifyP2MR vecAuditOpaqueRoot 0xc0 vecLeaf0Script [vecOpaqueSibling] = true ∧
    verifyP2MR vecLongScriptRoot 0xc0 vecLongScript260 [vecOpaqueSibling] = true ∧
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot (0xfc :: vecSighash.tail) vecCtr vecChains = false ∧
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot vecSighash vecCtr ([0xf0, 0x66] :: vecChains.tail) = false ∧
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot vecSighash (vecCtr + 1) vecChains = false ∧
    verifyP2MR vecP2MRRoot 0xc0 vecLeaf0Script [0x5a :: vecLeaf1Hash.tail] = false ∧
    verifyP2MRControlBlock bip360SingleLeafRoot 0xc0 bip360SingleLeafScript [] = false ∧
    taggedHash "P2MRLeaf" (0xc0 :: encodeCompactSize vecLeaf0Script.length ++ vecLeaf0Script) ≠
      tapLeafHash 0xc0 vecLeaf0Script :=
  ⟨live_hybrid_wotsc_verifies,
   live_p2mr_control_block_verifies.2.2.1,
   official_bip360_v013_test_vectors_verify.1,
   live_p2mr_audit_and_long_script_verify.1,
   live_p2mr_audit_and_long_script_verify.2,
   tamper_sighash_rejected,
   tamper_chain_rejected,
   tamper_counter_rejected,
   tamper_merkle_sibling_rejected,
   tamper_zero_parity_control_byte_rejected.1,
   tamper_legacy_tag_rejected⟩

/-- **Master Theorem 6 (Symbolic QROM Composition & Bit-Exact Stylized Security Accounting)**:
Unifies symbolic `RatQ` QROM advantage aggregation (`8 (Q + 1)^2 * c.total` under `QuantumQROMModel`)
with pure-kernel centibit-exact (`0.01`-bit) certifications under the declared tight and conservative
chain-hybrid accounting model across flagship 1-time `WOTS+C`, stateful `XMSS-WOTS+C`, stateless
`BTC-SLH-DSA-C`, and NIST FIPS 205 baselines. -/
theorem master_quantum_euf_cma_and_accounting
    (Q : Nat) (c : ProfileCoeffs) (p : PrimAdvantages)
    (hqrom : QuantumQROMModel Q c p) :
    RatQ.le (slhDsaCAdvSum p) (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.total) ∧
    certifyProfileAccounting prof_wots_128_196B_g20 327680 67305472 12567 11799 6133 5749 = true ∧
    certifyProfileAccounting prof_wots_128_opt_196B_g20 294912 106725376 12583 11733 6141 5716 = true ∧
    certifyProfileAccounting prof_wots_128_fast_243B_g16 294912 24477696 12583 11945 6141 5822 = true ∧
    certifyProfileAccounting prof_wots_128_fast_258B_g10 327680 16973824 12567 11998 6133 5849 = true ∧
    certifyProfileAccounting prof_wots_128_fast_259B_g12 327680 16973824 12567 11998 6133 5849 = true ∧
    certifyProfileAccounting prof_wots_128_strict_370B_g8 262400 4325632 12599 12195 6149 5947 = true ∧
    certifyProfileAccounting prof_xmss_q256_325B 393216 67371008 12541 11799 6120 5749 = true ∧
    certifyProfileAccounting prof_slh_128_q64_compact_4912B 468577 25503329 12516 11939 6108 5819 = true ∧
    certifyProfileAccounting prof_slh_128_q64_ultra_4204B 508252 67486044 12504 11799 6102 5749 = true ∧
    certifyProfileAccounting prof_slh_128_q20_compact_2822B 501345 17147489 12506 11996 6103 5848 = true ∧
    certifyProfileAccounting prof_slh_128_q1_compact_1888B 262144 262144 12600 12600 6150 6150 = true ∧
    certifyProfileAccounting prof_slh_192_q64_compact_11016B 478270 17124414 18913 18397 9306 9048 = true ∧
    certifyProfileAccounting prof_slh_256_q64_compact_19963B 490698 12942538 25309 24837 12504 12268 = true ∧
    certifyProfileAccounting prof_fips205_128s 394435 1311939 12541 12367 6120 6033 = true :=
  ⟨quantum_qrom_euf_cma_bound Q c p hqrom,
   acct_wots_128_196B_g20,
   acct_wots_128_opt_196B_g20,
   acct_wots_128_fast_243B_g16,
   acct_wots_128_fast_258B_g10,
   acct_wots_128_fast_259B_g12,
   acct_wots_128_strict_370B_g8,
   acct_xmss_q256_325B,
   acct_slh_128_q64_compact_4912B,
   acct_slh_128_q64_ultra_4204B,
   acct_slh_128_q20_compact_2822B,
   acct_slh_128_q1_compact_1888B,
   acct_slh_192_q64_compact_11016B,
   acct_slh_256_q64_compact_19963B,
   acct_fips205_128s⟩

/-- **Master Theorem 7 (Universal Stars-and-Bars Lower Bound, Universal IE=DP Continuity & Fast-Verify Breakthroughs)**:
Unifies the universal mixed-radix stars-and-bars cardinality upper bound
`N(ws, S) <= choose (V + l - 1) (l - 1)`, the universal inclusion-exclusion-to-DP equivalence
`ieCountHybrid w1 l1 w2 l2 S = countValidSum (replicate l1 w1 ++ replicate l2 w2) S`,
the universal `196 B` (`l = 12`) relaxed stars-and-bars lower-bound corollaries (`V_SB = 4,426` at `G <= 2^20`,
`V_SB = 3,439` at `G <= 2^24`, and `V = 2,060` impossible at `G <= 2^32`), and exact certification
+ `countValidSum` continuity of profiles `0x05` (`196 B`, `4,463` ops), `0x06` (`243 B`, `1,592` ops),
`0x07` (`258 B`, `1,804` ops), and `259 B` (`1,493` ops). -/
theorem master_stars_and_bars_and_fast_verify
    (ws : List Nat) (S : Nat) (hne : ws ≠ []) (hpos : ∀ w ∈ ws, 0 < w) (hle : S ≤ maxSum ws)
    (w1 l1 w2 l2 : Nat) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    countValidSum ws S ≤ choose (maxSum ws - S + ws.length - 1) (ws.length - 1) ∧
    ieCountHybrid w1 l1 w2 l2 S = countValidSum (List.replicate l1 w1 ++ List.replicate l2 w2) S ∧
    choose (4425 + 11) 11 * 2 ^ 20 < 2 ^ 128 ∧
    2 ^ 128 ≤ choose (4426 + 11) 11 * 2 ^ 20 ∧
    choose (3438 + 11) 11 * 2 ^ 24 < 2 ^ 128 ∧
    2 ^ 128 ≤ choose (3439 + 11) 11 * 2 ^ 24 ∧
    choose (2060 + 11) 11 * 2 ^ 32 < 2 ^ 128 ∧
    rec_128_opt_196B_g20.certValid = true ∧ rec_128_opt_196B_g20.verifOps = 4463 ∧
    rec_128_opt_196B_g20.nValid = countValidSum (List.replicate 6 1626 ++ List.replicate 6 1625) 15033 ∧
    rec_128_fast_243B_g16.certValid = true ∧ rec_128_fast_243B_g16.verifOps = 1592 ∧
    rec_128_fast_243B_g16.nValid = countValidSum (List.replicate 8 371 ++ List.replicate 7 370) 3953 ∧
    rec_128_fast_258B_g10.certValid = true ∧ rec_128_fast_258B_g10.verifOps = 1804 ∧
    rec_128_fast_258B_g10.nValid = countValidSum (List.replicate 16 256) 2278 ∧
    rec_128_fast_259B_g12.certValid = true ∧ rec_128_fast_259B_g12.verifOps = 1493 ∧
    rec_128_fast_259B_g12.nValid = countValidSum (List.replicate 16 256) 2589 :=
  ⟨stars_and_bars_cardinality_bound ws S hne hpos hle,
   ieCountHybrid_eq_countValidSum w1 l1 w2 l2 S hw1 hw2,
   impossibility_128bit_l12_g20.1,
   impossibility_128bit_l12_g20.2.1,
   impossibility_128bit_l12_g24.1,
   impossibility_128bit_l12_g24.2.1,
   impossibility_128bit_l12_avilalabs_2060_g32.1,
   cert_wots_128_opt_196B_g20.1, cert_wots_128_opt_196B_g20.2.2.2.2.2.1, cert_dpCount_wots_128_opt_196B_g20.2.1,
   cert_wots_128_fast_243B_g16.1, cert_wots_128_fast_243B_g16.2.2.2.2.2.1, cert_dpCount_wots_128_fast_243B_g16.2.1,
   cert_wots_128_fast_258B_g10.1, cert_wots_128_fast_258B_g10.2.2.2.2.1, cert_dpCount_wots_128_fast_258B_g10.2.1,
   cert_wots_128_fast_259B_g12.1, cert_wots_128_fast_259B_g12.2.2.2.2.1, cert_dpCount_wots_128_fast_259B_g12.2.1⟩

end BtcPQSigs.Main
