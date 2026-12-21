import BtcPQSigs

/-!
# Pure-Kernel Axiom Audit (`#print axioms` on ALL 265/265 Public Theorems — 100% Coverage Across All 9 Modules)

Every theorem printed below MUST depend exclusively on Lean 4's standard
kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all —
NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
-/

-- 1. FIPS 180-4 SHA-256, CompactSize, BIP-341/BIP-360 TapLeaf/TapBranch & BIP-350 Bech32m (19 theorems)
#print axioms BtcPQSigs.Sha256.encodeCompactSize_length
#print axioms BtcPQSigs.Sha256.decodeCompactSize_encodeCompactSize_lt253
#print axioms BtcPQSigs.Sha256.decodeCompactSize_encodeCompactSize_u16
#print axioms BtcPQSigs.Sha256.compactSize_boundaries
#print axioms BtcPQSigs.Sha256.compactSize_nonminimal_rejected
#print axioms BtcPQSigs.Sha256.bytesLe_antisymm_aux
#print axioms BtcPQSigs.Sha256.bytesLe_total
#print axioms BtcPQSigs.Sha256.tapBranchHash_comm
#print axioms BtcPQSigs.Sha256.sha256_length
#print axioms BtcPQSigs.Sha256.taggedHash_length
#print axioms BtcPQSigs.Sha256.p2mrScriptPubKey_length
#print axioms BtcPQSigs.Sha256.sha256_cavp_empty
#print axioms BtcPQSigs.Sha256.sha256_cavp_abc
#print axioms BtcPQSigs.Sha256.sha256_cavp_448bit
#print axioms BtcPQSigs.Sha256.sha256_cavp_896bit
#print axioms BtcPQSigs.Sha256.bech32m_bip350_official_vectors
#print axioms BtcPQSigs.Sha256.bip360_interop_audit_root_and_bc1z
#print axioms BtcPQSigs.Sha256.bip360_long_script_260B_compactsize
#print axioms BtcPQSigs.Sha256.bip341_bip360_two_leaf_op1_op2_interop

-- 2. Universal WOTS+C Antichain & Asymmetric-Sum Conservation (13 theorems)
#print axioms BtcPQSigs.WotsCAntichain.componentwiseLe_sum_le
#print axioms BtcPQSigs.WotsCAntichain.fixedSum_antichain
#print axioms BtcPQSigs.WotsCAntichain.wotsC_no_chain_extension_forgery
#print axioms BtcPQSigs.WotsCAntichain.validDigits_sum_le_maxSum
#print axioms BtcPQSigs.WotsCAntichain.asymmetric_sum_verify_cost
#print axioms BtcPQSigs.WotsCAntichain.fixedSum_verify_cost_exact
#print axioms BtcPQSigs.WotsCAntichain.asymmetric_sum_monotone_verify
#print axioms BtcPQSigs.WotsCAntichain.verifySteps_valid
#print axioms BtcPQSigs.WotsCAntichain.sumList_append
#print axioms BtcPQSigs.WotsCAntichain.prodList_append
#print axioms BtcPQSigs.WotsCAntichain.maxSum_append
#print axioms BtcPQSigs.WotsCAntichain.maxSum_replicate
#print axioms BtcPQSigs.WotsCAntichain.prodList_replicate

-- 3. Exact Generating-Function DP, Universal IE=DP Continuity & Hybrid Dominance under Exact XOF Domain (41 theorems)
#print axioms BtcPQSigs.WotsCExactDP.dpCount_eq_countValidSum
#print axioms BtcPQSigs.WotsCExactDP.length_enumValid
#print axioms BtcPQSigs.WotsCExactDP.sumList_dpPoly_eq_prodList
#print axioms BtcPQSigs.WotsCExactDP.ieCountHybrid_eq_dpCount
#print axioms BtcPQSigs.WotsCExactDP.ieCountHybrid_eq_countValidSum
#print axioms BtcPQSigs.WotsCExactDP.WotsCRecord.nValid_eq_dpCount
#print axioms BtcPQSigs.WotsCExactDP.WotsCRecord.nValid_eq_countValidSum
#print axioms BtcPQSigs.WotsCExactDP.WotsCRecord.certValid_implies_countValidSum_bounds
#print axioms BtcPQSigs.WotsCExactDP.ieCount_matches_dpCount_small1
#print axioms BtcPQSigs.WotsCExactDP.ieCount_matches_dpCount_small2
#print axioms BtcPQSigs.WotsCExactDP.ieCount_matches_dpCount_small3
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_196B_g20
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_196B_g24
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_opt_196B_g20
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_211B_g12
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_211B_g16
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_strict_243B_g12
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_strict_243B_g16
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_fast_243B_g16
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_258B_g12
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_fast_258B_g10
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_fast_259B_g12
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_338B_g8
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_strict_370B_g8
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_128_275B_ht
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_160_383B_g20
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_192_555B_g20
#print axioms BtcPQSigs.WotsCExactDP.cert_wots_256_996B_g24
#print axioms BtcPQSigs.WotsCExactDP.cert_dpCount_wots_128_opt_196B_g20
#print axioms BtcPQSigs.WotsCExactDP.cert_dpCount_wots_128_fast_243B_g16
#print axioms BtcPQSigs.WotsCExactDP.cert_dpCount_wots_128_fast_258B_g10
#print axioms BtcPQSigs.WotsCExactDP.cert_dpCount_wots_128_fast_259B_g12
#print axioms BtcPQSigs.WotsCExactDP.cert_dpCount_flagship_profiles
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_227B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_402B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_658B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_643B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_434B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_354B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_323B
#print axioms BtcPQSigs.WotsCExactDP.hybrid_strictly_beats_uniform_466B

-- 3b. Universal Stars-and-Bars Information-Theoretic Lower Bounds & Impossibility (15 theorems)
#print axioms BtcPQSigs.StarsAndBarsBound.binom_zero_right
#print axioms BtcPQSigs.StarsAndBarsBound.binom_gt_zero
#print axioms BtcPQSigs.StarsAndBarsBound.binom_self
#print axioms BtcPQSigs.StarsAndBarsBound.binom_mono_left
#print axioms BtcPQSigs.StarsAndBarsBound.binom_absorption
#print axioms BtcPQSigs.StarsAndBarsBound.binom_symm
#print axioms BtcPQSigs.StarsAndBarsBound.choose_eq_binom
#print axioms BtcPQSigs.StarsAndBarsBound.binom_hockey_stick
#print axioms BtcPQSigs.StarsAndBarsBound.dpCount_symm
#print axioms BtcPQSigs.StarsAndBarsBound.dpCount_le_starsBars
#print axioms BtcPQSigs.StarsAndBarsBound.stars_and_bars_cardinality_bound
#print axioms BtcPQSigs.StarsAndBarsBound.stars_and_bars_verify_budget_lower_bound
#print axioms BtcPQSigs.StarsAndBarsBound.impossibility_128bit_l12_g20
#print axioms BtcPQSigs.StarsAndBarsBound.impossibility_128bit_l12_g24
#print axioms BtcPQSigs.StarsAndBarsBound.impossibility_128bit_l12_avilalabs_2060_g32

-- 4. Exact Rational FORS+C Bounds & Stateless BTC-SLH-DSA-C (42 theorems)
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.le_refl
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.le_trans
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.add_le_add
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.mul_le_mul
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.pow_le_pow
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.pow_add
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.geometric_tail_bound_aux
#print axioms BtcPQSigs.ForsCRationalBound.RatQ.geometric_tail_bound
#print axioms BtcPQSigs.ForsCRationalBound.ceilDiv_sound
#print axioms BtcPQSigs.ForsCRationalBound.floorDiv_sound
#print axioms BtcPQSigs.ForsCRationalBound.dyadicCeil_sound
#print axioms BtcPQSigs.ForsCRationalBound.dyadicFloor_sound
#print axioms BtcPQSigs.ForsCRationalBound.dyadicSqUpper_sound
#print axioms BtcPQSigs.ForsCRationalBound.dyadicPow2UpperLoop_sound
#print axioms BtcPQSigs.ForsCRationalBound.dyadicPow2Upper_sound
#print axioms BtcPQSigs.ForsCRationalBound.bernoulli_nat_lower
#print axioms BtcPQSigs.ForsCRationalBound.certifyForsC_sound
#print axioms BtcPQSigs.ForsCRationalBound.cert_fips205_128s
#print axioms BtcPQSigs.ForsCRationalBound.cert_fips205_128f
#print axioms BtcPQSigs.ForsCRationalBound.cert_fips205_192s
#print axioms BtcPQSigs.ForsCRationalBound.cert_fips205_256s
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q64_compact_4912B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q64_ultra_4204B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q40_compact_3727B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q40_ultra_3280B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q32_compact_3352B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q32_ultra_3036B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q30_compact_3260B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q30_ultra_2924B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q20_compact_2822B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q20_ultra_2568B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q256_compact_2276B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q16_compact_2132B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q4_compact_2100B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_128_q1_compact_1888B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_192_q64_compact_11016B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_192_q64_ultra_9450B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_192_q20_compact_6630B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_192_q20_ultra_6078B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_256_q64_compact_19963B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_256_q64_ultra_16786B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_256_q20_compact_12105B
#print axioms BtcPQSigs.ForsCRationalBound.cert_slh_256_q20_ultra_11046B

-- 5. BIP-360 Witness Economics, SHRINCS BIP-363, AvilaLabs P2QOP & Inversion Theorems (17 theorems)
#print axioms BtcPQSigs.Bip360Economics.txVBytes_mono
#print axioms BtcPQSigs.Bip360Economics.txPerBlock_anti_mono
#print axioms BtcPQSigs.Bip360Economics.p2mrWeight_depth_step
#print axioms BtcPQSigs.Bip360Economics.baseline_p2tr_exact
#print axioms BtcPQSigs.Bip360Economics.baseline_fips205_128s_exact
#print axioms BtcPQSigs.Bip360Economics.baseline_shrincs_bip363_exact
#print axioms BtcPQSigs.Bip360Economics.baseline_avilalabs_p2qop_exact
#print axioms BtcPQSigs.Bip360Economics.baseline_mldsa44_exact
#print axioms BtcPQSigs.Bip360Economics.baseline_falcon512_exact
#print axioms BtcPQSigs.Bip360Economics.btc_slhdsa_c_q32_beats_mldsa44
#print axioms BtcPQSigs.Bip360Economics.btc_slhdsa_c_q20_beats_mldsa44_by_over_25pct
#print axioms BtcPQSigs.Bip360Economics.btc_slhdsa_c_q20_ultra_beats_mldsa44_by_36pct
#print axioms BtcPQSigs.Bip360Economics.xmss_wotsc_q256_beats_falcon512_by_over_2x
#print axioms BtcPQSigs.Bip360Economics.wotsc_onetime_reaches_78pct_p2tr_and_beats_falcon512
#print axioms BtcPQSigs.Bip360Economics.slhdsa_c_q64_throughput_gain_over_fips205
#print axioms BtcPQSigs.Bip360Economics.bip360_m1_flagship_exact
#print axioms BtcPQSigs.Bip360Economics.fast_verify_p2mr_weights_exact

-- 6. Exact-XOF Bijection, Instrumented SHA-256 Invocation Count, P2MR Completeness & Live Kernel Verification (23 theorems)
#print axioms BtcPQSigs.P2MRVerifier.reconstructNat_lt_prodList
#print axioms BtcPQSigs.P2MRVerifier.extractDigits_reconstructNat
#print axioms BtcPQSigs.P2MRVerifier.extractDigits_valid
#print axioms BtcPQSigs.P2MRVerifier.reconstructNat_extractDigits
#print axioms BtcPQSigs.P2MRVerifier.decodeDigestXOF_iff
#print axioms BtcPQSigs.P2MRVerifier.verifyWotsC_sha256_invocations_exact
#print axioms BtcPQSigs.P2MRVerifier.verifyWotsCCounted_fst_eq_verifyWotsC
#print axioms BtcPQSigs.P2MRVerifier.verifyWotsCCounted_snd_exact_of_accept
#print axioms BtcPQSigs.P2MRVerifier.chainIter_add
#print axioms BtcPQSigs.P2MRVerifier.chainIter_split_valid
#print axioms BtcPQSigs.P2MRVerifier.evalChains_complete
#print axioms BtcPQSigs.P2MRVerifier.p2mr_two_leaf_complete
#print axioms BtcPQSigs.P2MRVerifier.live_hybrid_wotsc_verifies
#print axioms BtcPQSigs.P2MRVerifier.live_p2mr_control_block_verifies
#print axioms BtcPQSigs.P2MRVerifier.live_p2mr_audit_and_long_script_verify
#print axioms BtcPQSigs.P2MRVerifier.tamper_sighash_rejected
#print axioms BtcPQSigs.P2MRVerifier.tamper_chain_rejected
#print axioms BtcPQSigs.P2MRVerifier.tamper_counter_rejected
#print axioms BtcPQSigs.P2MRVerifier.tamper_merkle_sibling_rejected
#print axioms BtcPQSigs.P2MRVerifier.tamper_legacy_tag_rejected
#print axioms BtcPQSigs.P2MRVerifier.live_bitcoin_core_p2mr_196B_witness_verifies
#print axioms BtcPQSigs.P2MRVerifier.official_bip360_v013_test_vectors_verify
#print axioms BtcPQSigs.P2MRVerifier.tamper_zero_parity_control_byte_rejected

-- 7. Deterministic Structural Witness Extraction, Non-Vacuity & Symbolic ROM/QROM Bounds (41 universal theorems)
#print axioms BtcPQSigs.QuantumEUFCMA.list_componentwiseLe_of_forall_getD
#print axioms BtcPQSigs.QuantumEUFCMA.antichain_exists_strict_backward_chain
#print axioms BtcPQSigs.QuantumEUFCMA.chainIterTweak_eq_chainIter
#print axioms BtcPQSigs.QuantumEUFCMA.chainIterTweak_add
#print axioms BtcPQSigs.QuantumEUFCMA.chainIterTweak_succ_last
#print axioms BtcPQSigs.QuantumEUFCMA.chainIterTweak_collision_of_ne
#print axioms BtcPQSigs.QuantumEUFCMA.chain_backward_step_implies_collision_or_preimage
#print axioms BtcPQSigs.QuantumEUFCMA.wotsc_forgery_implies_hash_break
#print axioms BtcPQSigs.QuantumEUFCMA.canonicalTapPair_eq_iff
#print axioms BtcPQSigs.QuantumEUFCMA.tapbranch_same_path_implies_collision
#print axioms BtcPQSigs.QuantumEUFCMA.merkle_diff_leaf_implies_tapbranch_collision
#print axioms BtcPQSigs.QuantumEUFCMA.merkle_positional_diff_leaf_implies_collision
#print axioms BtcPQSigs.QuantumEUFCMA.xmss_p2mr_forgery_implies_break
#print axioms BtcPQSigs.QuantumEUFCMA.xmss_break_queried_implies_wots_break
#print axioms BtcPQSigs.QuantumEUFCMA.hypertree_forgery_implies_break
#print axioms BtcPQSigs.QuantumEUFCMA.hypertree_break_zero_layers_implies_bottom_eq
#print axioms BtcPQSigs.QuantumEUFCMA.hypertree_break_distinct_bottom_implies_highest_divergent_layer
#print axioms BtcPQSigs.QuantumEUFCMA.ratQ_le_of_eq
#print axioms BtcPQSigs.QuantumEUFCMA.ratQ_add_zero_le
#print axioms BtcPQSigs.QuantumEUFCMA.ratQ_zero_add_le
#print axioms BtcPQSigs.QuantumEUFCMA.ratQ_mul_add_le
#print axioms BtcPQSigs.QuantumEUFCMA.ratQ_add_mul_le
#print axioms BtcPQSigs.QuantumEUFCMA.game_hop_telescoping
#print axioms BtcPQSigs.QuantumEUFCMA.wotsc_1time_euf_cma_bound
#print axioms BtcPQSigs.QuantumEUFCMA.xmss_wotsc_euf_cma_bound
#print axioms BtcPQSigs.QuantumEUFCMA.slhdsa_c_euf_cma_bound
#print axioms BtcPQSigs.QuantumEUFCMA.classicalROMModel_nonvacuous
#print axioms BtcPQSigs.QuantumEUFCMA.quantumQROMModel_nonvacuous
#print axioms BtcPQSigs.QuantumEUFCMA.classical_rom_euf_cma_bound
#print axioms BtcPQSigs.QuantumEUFCMA.quantum_qrom_euf_cma_bound
#print axioms BtcPQSigs.QuantumEUFCMA.classical_work_factor_of_coeff_bound
#print axioms BtcPQSigs.QuantumEUFCMA.quantum_work_factor_of_coeff_bound
#print axioms BtcPQSigs.QuantumEUFCMA.classical_centibit_sound
#print axioms BtcPQSigs.QuantumEUFCMA.quantum_centibit_sound
#print axioms BtcPQSigs.QuantumEUFCMA.ceilDiv_rescale_sound
#print axioms BtcPQSigs.QuantumEUFCMA.checkClassicalExactCb_implies_ratQ
#print axioms BtcPQSigs.QuantumEUFCMA.checkQromExactCb_implies_ratQ
#print axioms BtcPQSigs.QuantumEUFCMA.certified_profile_classical_work_factor
#print axioms BtcPQSigs.QuantumEUFCMA.certified_profile_classical_work_factor_cons
#print axioms BtcPQSigs.QuantumEUFCMA.certified_profile_qrom_work_factor
#print axioms BtcPQSigs.QuantumEUFCMA.certified_profile_qrom_work_factor_cons

-- 8. Bit-Exact Classical ROM & Quantum QROM Security Accounting Across All 46 Profiles (46 theorems)
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_196B_g20
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_196B_g24
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_opt_196B_g20
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_211B_g12
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_211B_g16
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_strict_243B_g12
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_strict_243B_g16
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_fast_243B_g16
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_258B_g12
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_fast_258B_g10
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_fast_259B_g12
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_338B_g8
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_strict_370B_g8
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_128_275B_ht
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_160_383B_g20
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_192_555B_g20
#print axioms BtcPQSigs.QuantumEUFCMA.acct_wots_256_996B_g24
#print axioms BtcPQSigs.QuantumEUFCMA.acct_xmss_q4_229B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_xmss_q16_261B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_xmss_q256_325B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q64_compact_4912B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q64_ultra_4204B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q40_compact_3727B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q40_ultra_3280B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q32_compact_3352B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q32_ultra_3036B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q30_compact_3260B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q30_ultra_2924B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q20_compact_2822B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q20_ultra_2568B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q256_compact_2276B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q16_compact_2132B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q4_compact_2100B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_128_q1_compact_1888B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_192_q64_compact_11016B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_192_q64_ultra_9450B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_192_q20_compact_6630B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_192_q20_ultra_6078B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_256_q64_compact_19963B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_256_q64_ultra_16786B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_256_q20_compact_12105B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_slh_256_q20_ultra_11046B
#print axioms BtcPQSigs.QuantumEUFCMA.acct_fips205_128s
#print axioms BtcPQSigs.QuantumEUFCMA.acct_fips205_128f
#print axioms BtcPQSigs.QuantumEUFCMA.acct_fips205_192s
#print axioms BtcPQSigs.QuantumEUFCMA.acct_fips205_256s

-- 9. Master Synthesis Theorems (7 theorems)
#print axioms BtcPQSigs.Main.master_wotsc_universal_foundations
#print axioms BtcPQSigs.Main.master_wotsc_flagship_and_dominance
#print axioms BtcPQSigs.Main.master_slhdsa_c_certified_records
#print axioms BtcPQSigs.Main.master_bip360_witness_inversion
#print axioms BtcPQSigs.Main.master_sha256_and_p2mr_e2e
#print axioms BtcPQSigs.Main.master_quantum_euf_cma_and_accounting
#print axioms BtcPQSigs.Main.master_stars_and_bars_and_fast_verify
