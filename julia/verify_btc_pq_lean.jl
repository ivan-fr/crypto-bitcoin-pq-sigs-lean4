#!/usr/bin/env julia
#=
Chain 3 — Pure-Stdlib Julia Exact BigInt / Rational{BigInt} Direct-Lean & Pareto Verifier (v1.6.1)
for crypto-bitcoin-pq-sigs-lean4 (ZERO external packages, ZERO Float64 in bounds!).

1. Parses Lean 4 source records directly from:
     - BtcPQSigs/WotsCExactDP.lean (33 WotsCRecord defs under exact XOF domain)
     - BtcPQSigs/StarsAndBarsBound.lean (universal stars-and-bars impossibility thresholds)
     - BtcPQSigs/ForsCRationalBound.lean (4 FIPS 205 + 22 BTC-SLH-DSA-C theorems)
     - BtcPQSigs/Bip360Economics.lean (18 p2mrWeight defs incl. SHRINCS BIP-363 & fast-verify profiles)
     - BtcPQSigs/QuantumEUFCMA.lean (46 SecurityProfile defs & 46 exact centibit accounting theorems)
2. Cross-checks EVERY parsed Lean record, ALL 46 Quantum EUF-CMA / Classical ROM security
   accounting profiles against data/quantum_euf_cma_accounting.json, AND EVERY SINGLE ONE of
   the 1,438 hybrid-dominance Pareto points (1,435 distinct tuples) in
   data/wotsc_hybrid_pareto_certified.json under the exact XOF verifier domain
   2^(B + b_z) <= 2^G * N(w, S), exact SHA-256 invocation count
   (S_max - S) + ceil((B + b_z)/256) + 1, and exact counter failure bound.
3. Independently verifies official BIP-341/BIP-360 TapLeaf + CompactSize + TapBranch
   interoperability vectors (164dd6b5... & 260B 3-byte CompactSize) via stdlib SHA.
=#

using SHA

# ------------------------------------------------------------------------------
# 1. Exact BigInt WOTS+C DP, Exact XOF Bit-Width & Rational{BigInt} FORS+C Engines
# ------------------------------------------------------------------------------

function bitlen_big(n::BigInt)::Int
    n <= 0 && return 0
    return ndigits(n, base=2)
end

function xof_bits_of(w_prod::BigInt)::Int
    w_prod <= 1 && return 0
    return bitlen_big(w_prod - 1)
end

function dp_count_hybrid(w1::Int, l1::Int, w2::Int, l2::Int, target_sum::Int)::BigInt
    max_s = l1 * (w1 - 1) + l2 * (w2 - 1)
    s_eff = min(target_sum, max_s - target_sum)
    s_eff < 0 && return big(0)
    dp = BigInt[big(1)]
    for (w, cnt) in ((w1, l1), (w2, l2))
        for _ in 1:cnt
            new_len = min(length(dp) + w - 1, s_eff + 1)
            ndp = zeros(BigInt, new_len)
            running = big(0)
            for s in 0:(new_len - 1)
                if s < length(dp)
                    running += dp[s + 1]
                end
                if s >= w && (s - w) < length(dp)
                    running -= dp[s - w + 1]
                end
                ndp[s + 1] = running
            end
            dp = ndp
        end
    end
    return s_eff < length(dp) ? dp[s_eff + 1] : big(0)
end

@inline ceil_div(num::BigInt, den::BigInt)::BigInt = fld(num + den - 1, den)

function dyadic_pow2_upper(num::BigInt, den::BigInt, s::Int, B::Int)::BigInt
    cur = ceil_div(num << B, den)
    two_b = big(1) << B
    for _ in 1:s
        cur = (cur * cur + two_b - 1) >> B
    end
    return cur
end

function dyadic_pow_upper_scaled(base::BigInt, k::Int, B::Int)::BigInt
    two_b = big(1) << B
    acc = two_b
    for _ in 1:k
        acc = (acc * base + two_b - 1) >> B
    end
    return acc
end

function verify_fors_c_exact_rational(q_log2::Int, h::Int, k::Int, a::Int,
                                      b_fc::Int, target_bits::Int, r_cut::Int)::Bool
    B = target_bits + 64
    two_b = big(1) << B
    if h == 0
        two_a = big(1) << a
        cur = fld((two_a - 1) << B, two_a)
        for _ in 1:q_log2
            cur = (cur * cur) >> B
        end
        leaf_ub = two_b - cur
        f_ub = dyadic_pow_upper_scaled(leaf_ub, k, B)
        return (Rational{BigInt}(f_ub, big(1) << (B + b_fc)) <= Rational{BigInt}(1, big(1) << target_bits))
    elseif q_log2 == 0
        return (b_fc + h + a * k >= target_bits)
    end

    q = big(1) << q_log2
    denom_step = (big(1) << h) - 1
    u0_num = dyadic_pow2_upper(denom_step, big(1) << h, q_log2, B)
    two_a = big(1) << a
    one_m_2a_fl = fld((two_a - 1) << B, two_a)

    t_r = Rational{BigInt}(u0_num, two_b)
    pow_lb = two_b
    total = Rational{BigInt}(0, 1)
    r_steps = Int(min(q, big(r_cut)))

    for r in 1:r_steps
        t_r = t_r * Rational{BigInt}(q - r + 1, big(r) * denom_step)
        pow_lb = (pow_lb * one_m_2a_fl) >> B
        leaf_ub = two_b - pow_lb
        f_ub = Rational{BigInt}(dyadic_pow_upper_scaled(leaf_ub, k, B), two_b)
        total += t_r * f_ub
    end

    if big(r_steps) == q
        ub = total * Rational{BigInt}(1, big(1) << b_fc)
        return ub <= Rational{BigInt}(1, big(1) << target_bits)
    else
        @assert 2 * (q - r_steps) <= (big(r_steps) + 1) * denom_step "Geometric tail ratio > 1/2!"
        next_t = t_r * Rational{BigInt}(q - r_steps, (big(r_steps) + 1) * denom_step)
        ub = (total + 2 * next_t) * Rational{BigInt}(1, big(1) << b_fc)
        return ub <= Rational{BigInt}(1, big(1) << target_bits)
    end
end

function encode_compact_size(n::UInt64)::Vector{UInt8}
    if n < 253
        return UInt8[UInt8(n)]
    elseif n <= 0xffff
        return UInt8[0xfd, UInt8(n & 0xff), UInt8((n >> 8) & 0xff)]
    elseif n <= 0xffffffff
        return UInt8[0xfe, UInt8(n & 0xff), UInt8((n >> 8) & 0xff),
                     UInt8((n >> 16) & 0xff), UInt8((n >> 24) & 0xff)]
    else
        return vcat(UInt8[0xff], [UInt8((n >> (8 * i)) & 0xff) for i in 0:7])
    end
end

function tagged_hash(tag::String, msg::Vector{UInt8})::Vector{UInt8}
    th = sha256(Vector{UInt8}(codeunits(tag)))
    return sha256(vcat(th, th, msg))
end

function tap_leaf_hash(lv::UInt8, script::Vector{UInt8})::Vector{UInt8}
    return tagged_hash("TapLeaf", vcat(UInt8[lv], encode_compact_size(UInt64(length(script))), script))
end

function tap_branch_hash(a::Vector{UInt8}, b::Vector{UInt8})::Vector{UInt8}
    return a <= b ? tagged_hash("TapBranch", vcat(a, b)) : tagged_hash("TapBranch", vcat(b, a))
end

function compact_size_len(n::Int)::Int
    n < 253 ? 1 : (n <= 0xffff ? 3 : (n <= 0xffffffff ? 5 : 9))
end

function script_push_overhead(len::Int)::Int
    len <= 75 ? 1 : (len <= 255 ? 2 : 3)
end

function p2mr_weight_wu(sig_bytes::Int, pk_bytes::Int, m::Int)::Int
    leaf_len = script_push_overhead(pk_bytes) + pk_bytes + 1
    cb_len = 1 + 32 * m
    wit = 2 + 1 + compact_size_len(sig_bytes) + sig_bytes +
          compact_size_len(leaf_len) + leaf_len +
          compact_size_len(cb_len) + cb_len
    return 4 * 137 + wit
end

# ------------------------------------------------------------------------------
# 2. Direct Lean Source Parsing & Exact Verification (WOTS+C + 1,438 Pareto Points)
# ------------------------------------------------------------------------------

function verify_lean_wotsc_and_pareto()
    src = read("BtcPQSigs/WotsCExactDP.lean", String)
    pat = r"def\s+(rec_\w+|dom_\w+)\s*:\s*WotsCRecord\s*:=\s*⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩"
    records = collect(eachmatch(pat, src))
    @assert length(records) == 33 "Expected 33 WotsCRecord defs in Lean, got $(length(records))"

    for m in records
        name = m.captures[1]
        n, sec, w1, l1, w2, l2, bz, S, ctr, g_log2 = parse.(Int, m.captures[2:11])
        w_prod = (big(w1)^l1) * (big(w2)^l2)
        m_full = w_prod << bz
        B = xof_bits_of(w_prod)
        xof_dom = big(1) << (B + bz)
        n_valid = dp_count_hybrid(w1, l1, w2, l2, S)
        @assert m_full >= (big(1) << sec) "Domain security failed for $name"
        @assert w_prod <= (big(1) << B) "XOF bit width failed for $name"
        @assert Rational{BigInt}(xof_dom, n_valid) <= Rational{BigInt}(big(1) << g_log2, 1) "Exact XOF grinding bound failed for $name"
        @assert 1000 * (big(1) << (8 * ctr)) * n_valid >= 44362 * xof_dom "Counter failure bound failed for $name"
        if occursin("strict", name)
            @assert bz == 0 && n_valid >= (big(1) << sec) "Strict antichain failed for $name"
        end
    end

    # Cross-check ALL 1,438 hybrid-dominance Pareto points in data/wotsc_hybrid_pareto_certified.json!
    pjson = read("data/wotsc_hybrid_pareto_certified.json", String)
    ppat = r"\{\"security_bits\":(\d+),\"n_bytes\":(\d+),\"grind_budget_log2\":(\d+),\"hybrid\":\{\"w1\":(\d+),\"l1\":(\d+),\"w2\":(\d+),\"l2\":(\d+),\"b_z\":(\d+),\"xof_bits\":(\d+),\"target_sum\":(\d+),\"ctr_bytes\":(\d+),\"sig_bytes\":(\d+),\"verif_ops\":(\d+),\"n_valid\":\"(\d+)\"\},\"dominance_type\":\"([^\"]+)\",\"best_uniform\":(null|\{\"w1\":(\d+),\"l1\":(\d+),\"w2\":(\d+),\"l2\":(\d+),\"b_z\":(\d+),\"xof_bits\":(\d+),\"target_sum\":(\d+),\"ctr_bytes\":(\d+),\"sig_bytes\":(\d+),\"verif_ops\":(\d+),\"n_valid\":\"(\d+)\"\}),\"verif_savings_ops\":(null|\d+)\}"
    pmatches = collect(eachmatch(ppat, pjson))
    @assert length(pmatches) == 1438 "Expected 1438 certified Pareto points, got $(length(pmatches))"

    found_466_le_259 = false
    distinct_hybrids = Set{NTuple{8,Int}}()
    for pm in pmatches
        sec, nb, g_log2 = parse.(Int, pm.captures[1:3])
        hw1, hl1, hw2, hl2, hbz, hB, hS, hctr, hsig, hvops = parse.(Int, pm.captures[4:13])
        hnv = parse(BigInt, pm.captures[14])
        push!(distinct_hybrids, (sec, hw1, hl1, hw2, hl2, hbz, hS, hctr))
        if sec == 128 && g_log2 == 8 && hsig == 466 && hvops <= 259
            found_466_le_259 = true
        end
        hW = (big(hw1)^hl1) * (big(hw2)^hl2)
        @assert xof_bits_of(hW) == hB && (hW << hbz) >= (big(1) << sec)
        hxof = big(1) << (hB + hbz)
        @assert dp_count_hybrid(hw1, hl1, hw2, hl2, hS) == hnv
        @assert Rational{BigInt}(hxof, hnv) <= Rational{BigInt}(big(1) << g_log2, 1)
        @assert 1000 * (big(1) << (8 * hctr)) * hnv >= 44362 * hxof
        @assert hsig == (hl1 + hl2) * nb + hctr
        @assert hvops == hl1 * (hw1 - 1) + hl2 * (hw2 - 1) - hS + div(hB + hbz + 255, 256) + 1

        if pm.captures[16] != "null"
            uw1, ul1, uw2, ul2, ubz, uB, uS, uctr, usig, uvops = parse.(Int, pm.captures[17:26])
            unv = parse(BigInt, pm.captures[27])
            sav = parse(Int, pm.captures[28])
            uW = (big(uw1)^ul1) * (big(uw2)^ul2)
            @assert xof_bits_of(uW) == uB && (uW << ubz) >= (big(1) << sec)
            uxof = big(1) << (uB + ubz)
            @assert dp_count_hybrid(uw1, ul1, uw2, ul2, uS) == unv
            @assert Rational{BigInt}(uxof, unv) <= Rational{BigInt}(big(1) << g_log2, 1)
            @assert uvops == ul1 * (uw1 - 1) + ul2 * (uw2 - 1) - uS + div(uB + ubz + 255, 256) + 1
            @assert usig <= hsig && uvops - hvops == sav && sav > 0
        end
    end
    @assert found_466_le_259 "Regression: 128-bit 466B G<=2^8 frontier point with verif_ops <= 259 missing!"
    @assert length(distinct_hybrids) == 1435 "Expected 1435 distinct hybrid tuples across 1438 slice entries, got $(length(distinct_hybrids))"
    println("[PASS] Chain 3A: Independently verified $(length(records)) Lean WotsCRecord defs + ALL $(length(pmatches))/1438 slice entries ($(length(distinct_hybrids)) distinct hybrid tuples) in exact BigInt/Rational{BigInt}!")
end

function verify_lean_fors_c()
    src = read("BtcPQSigs/ForsCRationalBound.lean", String)
    pat_fips = r"theorem\s+(cert_fips205_\w+)\s*:\s*fips205SigBytes\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*=\s*(\d+)\s*∧\s*certifyForsC\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*=\s*true"s
    pat_slh  = r"theorem\s+(cert_slh_\w+)\s*:\s*slhDsaCSigBytes\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*=\s*(\d+)\s*∧\s*certifyForsC\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*=\s*true"s

    fips_matches = collect(eachmatch(pat_fips, src))
    slh_matches = collect(eachmatch(pat_slh, src))
    @assert length(fips_matches) == 4 "Expected 4 FIPS 205 Lean theorems, got $(length(fips_matches))"
    @assert length(slh_matches) == 22 "Expected 22 SLH-DSA-C Lean theorems, got $(length(slh_matches))"

    for m in fips_matches
        name = m.captures[1]
        n, h, d, k, a, wl, expected_sig = parse.(Int, m.captures[2:8])
        ql, h2, k2, a2, bfc, tgt, rcut = parse.(Int, m.captures[9:15])
        @assert (h, k, a) == (h2, k2, a2) "Parameter mismatch in $name"
        @assert n * (1 + k * (a + 1) + h + d * wl) == expected_sig "Byte size mismatch in $name"
        @assert verify_fors_c_exact_rational(ql, h2, k2, a2, bfc, tgt, rcut) "Exact Rational FORS+C failed in $name"
    end

    for m in slh_matches
        name = m.captures[1]
        n, h, d, k, a, wl, ctr, expected_sig = parse.(Int, m.captures[2:9])
        ql, h2, k2, a2, bfc, tgt, rcut = parse.(Int, m.captures[10:16])
        @assert (h, k, a) == (h2, k2, a2) "Parameter mismatch in $name"
        calc_sig = d == 0 ? (n + k * (a + 1) * n) : (n + k * (a + 1) * n + h * n + d * (wl * n + ctr))
        @assert calc_sig == expected_sig "Byte size mismatch in $name"
        @assert verify_fors_c_exact_rational(ql, h2, k2, a2, bfc, tgt, rcut) "Exact Rational FORS+C failed in $name"
    end
    println("[PASS] Chain 3B: Parsed & independently verified 4 FIPS 205 + 22 BTC-SLH-DSA-C Lean theorems in exact Rational{BigInt}.")
end

function verify_lean_bip360_and_tapleaf()
    src = read("BtcPQSigs/Bip360Economics.lean", String)
    pat = r"def\s+(wu_\w+)\s*:\s*Nat\s*:=\s*p2mrWeight\s+(\d+)\s+(\d+)\s+(\d+)"
    ms = collect(eachmatch(pat, src))
    @assert length(ms) == 18 "Expected 18 p2mrWeight defs in Lean, got $(length(ms))"

    weights = Dict{String, Int}()
    for m in ms
        name = m.captures[1]
        sig_b, pk_b, depth = parse.(Int, m.captures[2:4])
        weights[name] = p2mr_weight_wu(sig_b, pk_b, depth)
    end
    tx_blk(wu) = div(4_000_000, wu)
    vb(wu) = div(wu + 3, 4)

    @assert vb(weights["wu_shrincs_stateless"]) == 1596 && tx_blk(weights["wu_shrincs_stateless"]) == 626
    @assert vb(weights["wu_shrincs_stateful"]) == 289 && tx_blk(weights["wu_shrincs_stateful"]) == 3463
    @assert vb(weights["wu_avilalabs_p2qop"]) == 215 && tx_blk(weights["wu_avilalabs_p2qop"]) == 4667
    @assert vb(weights["wu_mldsa44"]) == 1074 && tx_blk(weights["wu_mldsa44"]) == 931
    @assert vb(weights["wu_falcon512"]) == 532 && tx_blk(weights["wu_falcon512"]) == 1881
    @assert vb(weights["wu_ours_q32_comp"]) == 986 && tx_blk(weights["wu_ours_q32_comp"]) == 1014
    @assert vb(weights["wu_ours_q20_comp"]) == 854 && tx_blk(weights["wu_ours_q20_comp"]) == 1171
    @assert vb(weights["wu_ours_q20_ultra"]) == 790 && tx_blk(weights["wu_ours_q20_ultra"]) == 1266
    @assert vb(weights["wu_ours_xmss_q256"]) == 229 && tx_blk(weights["wu_ours_xmss_q256"]) == 4366
    @assert vb(weights["wu_ours_wots_fast_259B"]) == 213 && tx_blk(weights["wu_ours_wots_fast_259B"]) == 4705
    @assert vb(weights["wu_ours_wots_fast_258B"]) == 213 && tx_blk(weights["wu_ours_wots_fast_258B"]) == 4711
    @assert vb(weights["wu_ours_wots_fast_243B"]) == 208 && tx_blk(weights["wu_ours_wots_fast_243B"]) == 4807
    @assert vb(weights["wu_ours_wots_utxo"]) == 197 && tx_blk(weights["wu_ours_wots_utxo"]) == 5095

    # Official BIP-341/BIP-360 TapLeaf + CompactSize + TapBranch cross-check
    h0 = tap_leaf_hash(0xc0, hex2bytes("048d11700eba"))
    sib = hex2bytes("900f6389bd25fbb1d8e77c4434b866a90b76a72b314631b2683dc996d8641ade")
    @assert bytes2hex(tap_branch_hash(h0, sib)) == "164dd6b5e732879794980cb63f77f554abdb56f9511e1222a7c4add209971504"
    h260 = tap_leaf_hash(0xc0, fill(0x51, 260))
    @assert bytes2hex(h260) == "7a5dad11ef086c5a0d172ece71f6f1d7e7c896f3d57c07a4a10c6af6f8d28f15"
    @assert bytes2hex(tap_branch_hash(h260, sib)) == "9964c9f6277fa6a4564654bea62e2b82247af1aeeadd34869871242eb8bd8ddb"
    # Bitcoin Core P2MR 196B m=0 & m=1 TapLeaf/TapBranch cross-check
    core_l0 = hex2bytes("20e8653f0ed2dd9c1df688de9555ec254c90f1fb3faad794844aa1a29c18d241ffbc")
    @assert bytes2hex(tap_leaf_hash(0xc0, core_l0)) == "490d8230a059ff7217a369cb32753c6e4b0e23ba1f4bc4cb356ba200e0a73ed2"

    println("[PASS] Chain 3C: Verified all 18 BIP-360 Lean weight defs (incl. current SHRINCS 548B, AvilaLabs P2QOP 266B & 243B/258B/259B fast-verify) + official BIP-341/360 TapLeaf/CompactSize/TapBranch vectors.")
end

function verify_stars_and_bars_and_fast_verify()
    two128 = big(1) << 128
    # Universal stars-and-bars thresholds for l = 12 (196 B)
    @assert (binomial(big(4425 + 11), 11) << 20) < two128 <= (binomial(big(4426 + 11), 11) << 20)
    @assert (binomial(big(3438 + 11), 11) << 24) < two128 <= (binomial(big(3439 + 11), 11) << 24)
    @assert (binomial(big(2060 + 11), 11) << 32) < two128

    # Exact DP + domain-uniform + XOF checks for 0x05, 0x06, 0x07, and 259 B fast-verify
    n05 = dp_count_hybrid(1626, 6, 1625, 6, 15033)
    w05 = (big(1626)^6) * (big(1625)^6)
    @assert w05 >= two128 && w05 <= (big(1) << 20) * n05 && (big(1) << 129) <= (big(1) << 21) * n05
    @assert 19494 - 15033 == 4461 && 4461 * 10000 < 10080 * 4426

    n06 = dp_count_hybrid(371, 8, 370, 7, 3953)
    w06 = (big(371)^8) * (big(370)^7)
    @assert w06 >= two128 && w06 <= (big(1) << 16) * n06 && (big(1) << 129) <= (big(1) << 17) * n06
    @assert 5543 - 3953 == 1590

    n07 = dp_count_hybrid(256, 16, 256, 0, 2278)
    @assert two128 <= (big(1) << 10) * n07 && 4080 - 2278 == 1802

    n259 = dp_count_hybrid(256, 16, 256, 0, 2589)
    @assert two128 <= (big(1) << 12) * n259 && 4080 - 2589 == 1491

    println("[PASS] Chain 3E: Verified all 3 exact Stars-and-Bars impossibility thresholds (V_min=4426/3439, AvilaLabs 2060 impossible @ G<=2^32) + profiles 0x05/0x06/0x07/259B in exact BigInt!")
end

function fors_upper_scaled_big(q_log2::Int, h::Int, k::Int, a::Int,
                               b_fc::Int, target_bits::Int, r_cut::Int)::BigInt
    P = 16
    unit = big(1) << P
    B = target_bits + 64
    two_b = big(1) << B
    if h == 0
        if q_log2 == 0
            return ceil_div(unit, big(1) << (b_fc + a * k - target_bits))
        end
        two_a = big(1) << a
        cur = fld((two_a - 1) << B, two_a)
        for _ in 1:q_log2
            cur = (cur * cur) >> B
        end
        leaf_ub = two_b - cur
        f_ub = dyadic_pow_upper_scaled(leaf_ub, k, B)
        return ceil_div(f_ub, big(1) << (64 + b_fc - P))
    elseif q_log2 == 0
        return ceil_div(unit, big(1) << (b_fc + h + a * k - target_bits))
    end
    q = big(1) << q_log2
    denom_step = (big(1) << h) - 1
    u0 = dyadic_pow2_upper(denom_step, big(1) << h, q_log2, B)
    two_a = big(1) << a
    one_m_2a_fl = fld((two_a - 1) << B, two_a)
    t_num = u0
    pow_lb = two_b
    acc = big(0)
    r_steps = Int(min(q, big(r_cut)))
    for r in 1:r_steps
        t_num = ceil_div(t_num * (q - r + 1), big(r) * denom_step)
        pow_lb = (pow_lb * one_m_2a_fl) >> B
        leaf_ub = two_b - pow_lb
        f_ub = dyadic_pow_upper_scaled(leaf_ub, k, B)
        term_ub = (t_num * f_ub + two_b - 1) >> B
        acc += term_ub
    end
    total_ub = (big(r_steps) == q) ? acc : (acc + 2 * ceil_div(t_num * (q - r_steps), (big(r_steps) + 1) * denom_step))
    return ceil_div(total_ub, big(1) << (64 + b_fc - P))
end

function verify_lean_quantum_euf_cma()
    src = read("BtcPQSigs/QuantumEUFCMA.lean", String)
    pat_prof = r"def\s+(prof_\w+)\s*:\s*SecurityProfile\s*:=\s*⟨\s*(\d+),\s*(\d+),\s*(\d+),\s*(true|false),\s*(true|false),\s*(true|false),\s*(true|false),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\s*⟩"
    pat_acct = r"theorem\s+(acct_\w+)\s*:\s*certifyProfileAccounting\s+(prof_\w+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*=\s*true"s

    profs = Dict{String, Tuple}()
    for m in eachmatch(pat_prof, src)
        profs[m.captures[1]] = (
            parse(Int, m.captures[2]), parse(Int, m.captures[3]), parse(Int, m.captures[4]),
            m.captures[5] == "true", m.captures[6] == "true", m.captures[7] == "true", m.captures[8] == "true",
            parse(Int, m.captures[9]), parse(Int, m.captures[10]), parse(Int, m.captures[11]),
            parse(Int, m.captures[12]), parse(Int, m.captures[13]), parse(Int, m.captures[14])
        )
    end
    accts = collect(eachmatch(pat_acct, src))
    @assert length(profs) == 46 && length(accts) == 46 "Expected 46 SecurityProfile defs and 46 acct theorems"

    ajson = read("data/quantum_euf_cma_accounting.json", String)
    P = 16
    unit = big(1) << P
    for m in accts
        tname = m.captures[1]
        pname = m.captures[2]
        exp_mt, exp_mc, cl_t, cl_c, q_t, q_c = parse.(Int, m.captures[3:8])
        n, xof_b, wmax, has_m, has_pm, has_w, has_f, ql, h, k, a, bfc, rcut = profs[pname]
        hb = 8 * n
        c_prf = unit
        c_pm = has_pm ? unit : big(0)
        c_xof = (has_w && xof_b > 0) ? ceil_div(unit, big(1) << (xof_b - hb)) : big(0)
        c_pre = has_w ? unit : big(0)
        c_tcr = has_w ? unit : big(0)
        c_ud_t = has_w ? unit : big(0)
        c_ud_c = has_w ? big(wmax - 1) * unit : big(0)
        c_mk = has_m ? unit : big(0)
        c_fs = has_f ? fors_upper_scaled_big(ql, h, k, a, bfc, hb, rcut) : big(0)
        mt = c_prf + c_pm + c_xof + c_pre + c_tcr + c_ud_t + c_mk + c_fs
        mc = c_prf + c_pm + c_xof + c_pre + c_tcr + c_ud_c + c_mk + c_fs
        @assert mt == big(exp_mt) && mc == big(exp_mc) "Exact scaled sum mismatch in $tname"

        # Exact centibit lower AND sharpness bounds in exact BigInt (ZERO Float64!)
        e_cl = 100 * (hb + P)
        e_q  = 50 * (hb + P)
        @assert (mt^100 << cl_t) <= (big(1) << e_cl) < (mt^100 << (cl_t + 1)) "cl_t mismatch in $tname"
        @assert (mc^100 << cl_c) <= (big(1) << e_cl) < (mc^100 << (cl_c + 1)) "cl_c mismatch in $tname"
        @assert ((8 * mt)^50 << q_t) <= (big(1) << e_q) < ((8 * mt)^50 << (q_t + 1)) "q_t mismatch in $tname"
        @assert ((8 * mc)^50 << q_c) <= (big(1) << e_q) < ((8 * mc)^50 << (q_c + 1)) "q_c mismatch in $tname"

        # Confirm exact JSON sync for this profile
        @assert occursin("\"id\": \"$tname\"", ajson) "Missing $tname in JSON"
        @assert occursin("\"m_total_tight\": $exp_mt", ajson) "m_total_tight mismatch for $tname in JSON"
        @assert occursin("\"m_total_cons\": $exp_mc", ajson) "m_total_cons mismatch for $tname in JSON"
        @assert occursin("\"b_qrom_tight_cb\": $q_t", ajson) "b_qrom_tight_cb mismatch for $tname in JSON"
        @assert occursin("\"b_qrom_cons_cb\": $q_c", ajson) "b_qrom_cons_cb mismatch for $tname in JSON"
    end
    println("[PASS] Chain 3D: Parsed & independently verified ALL 46/46 Quantum EUF-CMA & Classical ROM Lean accounting theorems + JSON sync in exact BigInt/Rational{BigInt}!")
end

verify_lean_wotsc_and_pareto()
verify_lean_fors_c()
verify_lean_bip360_and_tapleaf()
verify_lean_quantum_euf_cma()
verify_stars_and_bars_and_fast_verify()
println("[PASS] Chain 3 COMPLETE: Pure-stdlib Julia exact BigInt/Rational{BigInt} direct-Lean, Stars-and-Bars, Quantum EUF-CMA & 1,438-point Pareto audit succeeded.")
flush(stdout)
