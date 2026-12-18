#!/usr/bin/env python3
"""12-Case Automated Adversarial Negative Tamper Suite for Chain 4 (Python Verifier, v1.4.0).

Mutates temporary copies of data/*.json, data/SHA256SUMS, Lean sources, and
paper/Bitcoin_PQ_Sigs_Lean4.tex and asserts that verify_btc_pq_json.py REJECTS
every single mutation with a non-zero exit code!
Includes Case 9 (exact XOF digest-domain audit bug), Case 10 (premature-pruning
regression at 128-bit 466 B, G <= 2^8), and Case 11 (inflating a Quantum QROM
EUF-CMA security bit bound upward by +1 bit in JSON/paper)!
"""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parent.parent
VERIFIER = REPO_DIR / "python" / "verify_btc_pq_json.py"


def clone_repo_to_temp(tmp: Path) -> Path:
    dst = tmp / "repo"
    shutil.copytree(REPO_DIR / "data", dst / "data")
    shutil.copytree(REPO_DIR / "BtcPQSigs", dst / "BtcPQSigs")
    if (REPO_DIR / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").exists():
        (dst / "paper").mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO_DIR / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex", dst / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex")
    return dst


def update_sha256sums(dst: Path) -> None:
    data_dir = dst / "data"
    files = [
        "bip360_economics.json",
        "bitcoin_core_p2mr_vectors.json",
        "p2mr_test_vectors.json",
        "quantum_euf_cma_accounting.json",
        "slhdsa_c_stateless_records.json",
        "wotsc_hybrid_pareto_certified.json",
        "wotsc_hybrid_records.json",
    ]
    lines = [f"{hashlib.sha256((data_dir / f).read_bytes()).hexdigest()}  {f}" for f in files]
    (data_dir / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_verifier(dst: Path, check_paper: bool = False) -> subprocess.CompletedProcess:
    cmd = [sys.executable, str(VERIFIER), "--repo-dir", str(dst)]
    if check_paper:
        cmd.append("--check-paper")
    return subprocess.run(cmd, capture_output=True, text=True)


def assert_rejected(label: str, proc: subprocess.CompletedProcess) -> None:
    if proc.returncode == 0:
        raise AssertionError(f"NEGATIVE TEST FAILED ({label}): tampered copy was accepted!")
    print(f"  [PASS] Rejected tamper: {label}")


def dp_count(w1: int, l1: int, w2: int, l2: int, target_sum: int) -> int:
    max_s = l1 * (w1 - 1) + l2 * (w2 - 1)
    s_eff = min(target_sum, max_s - target_sum)
    dp = [1]
    for w, cnt in ((w1, l1), (w2, l2)):
        for _ in range(cnt):
            nlen = min(len(dp) + w - 1, s_eff + 1)
            ndp = [0] * nlen
            run = 0
            for s in range(nlen):
                if s < len(dp):
                    run += dp[s]
                if s >= w and (s - w) < len(dp):
                    run -= dp[s - w]
                ndp[s] = run
            dp = ndp
    return dp[s_eff]


def main() -> int:
    has_paper = (REPO_DIR / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").exists()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        # Case 1: Tamper SHA256SUMS manifest
        d1 = clone_repo_to_temp(tmp / "c1")
        s1 = (d1 / "data" / "SHA256SUMS").read_text(encoding="utf-8")
        flipped = ("1" if s1[0] == "0" else "0") + s1[1:]
        (d1 / "data" / "SHA256SUMS").write_text(flipped, encoding="utf-8")
        assert_rejected("1. Corrupted data/SHA256SUMS hash", run_verifier(d1))

        # Case 2: Mutate exact BigInt DP cardinality n_valid in wotsc_hybrid_records.json
        d2 = clone_repo_to_temp(tmp / "c2")
        j2 = json.loads((d2 / "data" / "wotsc_hybrid_records.json").read_text(encoding="utf-8"))
        j2["flagship_records"][0]["n_valid"] = str(int(j2["flagship_records"][0]["n_valid"]) + 1)
        (d2 / "data" / "wotsc_hybrid_records.json").write_text(json.dumps(j2, indent=2), encoding="utf-8")
        update_sha256sums(d2)
        assert_rejected("2. Mutated BigInt DP cardinality n_valid (+1)", run_verifier(d2))

        # Case 3: Mutate WOTS+C signature byte length (196 -> 195)
        d3 = clone_repo_to_temp(tmp / "c3")
        j3 = json.loads((d3 / "data" / "wotsc_hybrid_records.json").read_text(encoding="utf-8"))
        j3["flagship_records"][0]["sig_bytes_no_r"] = 195
        (d3 / "data" / "wotsc_hybrid_records.json").write_text(json.dumps(j3, indent=2), encoding="utf-8")
        update_sha256sums(d3)
        assert_rejected("3. Mutated WOTS+C sig_bytes_no_r (196 -> 195)", run_verifier(d3))

        # Case 4: Weaken SLH-DSA-C parameter k_active (7 -> 6) so exact Fraction FORS+C fails
        d4 = clone_repo_to_temp(tmp / "c4")
        j4 = json.loads((d4 / "data" / "slhdsa_c_stateless_records.json").read_text(encoding="utf-8"))
        p0 = j4["stateless_profiles"][1]
        p0["k_active"] -= 1
        p0["sig_bytes"] -= (p0["a"] + 1) * p0["n_bytes"]
        (d4 / "data" / "slhdsa_c_stateless_records.json").write_text(json.dumps(j4, indent=2), encoding="utf-8")
        update_sha256sums(d4)
        assert_rejected("4. Weakened SLH-DSA-C k_active (fails exact Fraction FORS+C bound)", run_verifier(d4))

        # Case 5: Mutate BIP-360 vbytes_m0 (-1 vB)
        d5 = clone_repo_to_temp(tmp / "c5")
        j5 = json.loads((d5 / "data" / "bip360_economics.json").read_text(encoding="utf-8"))
        j5["schemes"][11]["vbytes_m0"] -= 1
        (d5 / "data" / "bip360_economics.json").write_text(json.dumps(j5, indent=2), encoding="utf-8")
        update_sha256sums(d5)
        assert_rejected("5. Mutated BIP-360 vbytes_m0 (-1 vB)", run_verifier(d5))

        # Case 6: Flip 1 hex nibble in live P2MR root
        d6 = clone_repo_to_temp(tmp / "c6")
        j6 = json.loads((d6 / "data" / "p2mr_test_vectors.json").read_text(encoding="utf-8"))
        old_root = j6["p2mr_signed_vectors"][1]["p2mr_root_hex"]
        j6["p2mr_signed_vectors"][1]["p2mr_root_hex"] = ("0" if old_root[0] != "0" else "1") + old_root[1:]
        (d6 / "data" / "p2mr_test_vectors.json").write_text(json.dumps(j6, indent=2), encoding="utf-8")
        update_sha256sums(d6)
        assert_rejected("6. Forged P2MR root hex in live vector", run_verifier(d6))

        # Case 7: Desync Lean WotsCExactDP.lean vs JSON
        d7 = clone_repo_to_temp(tmp / "c7")
        l7 = (d7 / "BtcPQSigs" / "WotsCExactDP.lean").read_text(encoding="utf-8")
        (d7 / "BtcPQSigs" / "WotsCExactDP.lean").write_text(
            l7.replace("7135, 4, 20⟩", "7136, 4, 20⟩", 1), encoding="utf-8"
        )
        assert_rejected("7. Desynchronized Lean WotsCExactDP.lean vs JSON", run_verifier(d7))

        # Case 8: Mutate a verified table number in paper/Bitcoin_PQ_Sigs_Lean4.tex
        d8 = clone_repo_to_temp(tmp / "c8")
        if has_paper:
            p8 = (d8 / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").read_text(encoding="utf-8")
            (d8 / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").write_text(
                p8.replace("4,912", "4,911").replace("4912", "4911"), encoding="utf-8"
            )
            assert_rejected("8. Desynchronized LaTeX table value in paper (4,912 -> 4,911)", run_verifier(d8, check_paper=True))
        else:
            j8 = json.loads((d8 / "data" / "wotsc_hybrid_records.json").read_text(encoding="utf-8"))
            j8["pareto_dominance_counts"]["total"] = 1438
            (d8 / "data" / "wotsc_hybrid_records.json").write_text(json.dumps(j8, indent=2), encoding="utf-8")
            update_sha256sums(d8)
            assert_rejected("8. Tampered total Pareto dominance count (1439 -> 1438)", run_verifier(d8))

        # Case 9: Exact audit-bug regression test — inject a non-power-of-2 record (96^4 * 64^17, S=761, G=2^8)
        # that passes W * 2^bz <= G * N (255.0 <= 256) but FAILS exact XOF domain 2^(B + bz) <= G * N (403.0 > 256)!
        d9 = clone_repo_to_temp(tmp / "c9")
        j9 = json.loads((d9 / "data" / "wotsc_hybrid_records.json").read_text(encoding="utf-8"))
        W_bad = (96 ** 4) * (64 ** 17)
        B_bad = (W_bad - 1).bit_length()
        xof_bad = 1 << B_bad
        nv_bad = dp_count(96, 4, 64, 17, 761)
        assert W_bad <= 256 * nv_bad and xof_bad > 256 * nv_bad
        g_frac = Fraction(xof_bad, nv_bad)
        bad_rec = dict(j9["flagship_records"][9])
        bad_rec.update({
            "id": "tamper_xof_domain_violation",
            "w1": 96, "l1": 4, "w2": 64, "l2": 17, "b_z": 0, "xof_bits": B_bad,
            "target_sum": 761, "max_sum": 1451, "verif_chain_hashes": 690, "total_verif_sha256": 692,
            "w_prod": str(W_bad), "m_full": str(W_bad), "xof_domain": str(xof_bad), "n_valid": str(nv_bad),
            "grind_ratio_num": str(g_frac.numerator), "grind_ratio_den": str(g_frac.denominator),
        })
        j9["flagship_records"].append(bad_rec)
        (d9 / "data" / "wotsc_hybrid_records.json").write_text(json.dumps(j9, indent=2), encoding="utf-8")
        update_sha256sums(d9)
        assert_rejected("9. Exact XOF digest-domain violation (2^(B+bz) > G*N while W*2^bz <= G*N)", run_verifier(d9))

        # Case 10: Premature-pruning regression test — downgrade 128-bit 466B G<=2^8 back to the
        # old v1.1.0 pruned candidate (24x25 + 12x4, S=360, verif_ops=261) and assert rejection!
        d10 = clone_repo_to_temp(tmp / "c10")
        p10 = json.loads((d10 / "data" / "wotsc_hybrid_pareto_certified.json").read_text(encoding="utf-8"))
        patched = False
        for pt in p10["points"]:
            if pt["security_bits"] == 128 and pt["grind_budget_log2"] == 8 and pt["hybrid"]["sig_bytes"] == 466:
                nv_old = dp_count(24, 25, 12, 4, 360)
                pt["hybrid"].update({
                    "w1": 24, "l1": 25, "w2": 12, "l2": 4, "b_z": 0, "xof_bits": 129,
                    "target_sum": 360, "ctr_bytes": 2, "sig_bytes": 466, "verif_ops": 261,
                    "n_valid": str(nv_old),
                })
                pt["verif_savings_ops"] = pt["best_uniform"]["verif_ops"] - 261
                patched = True
                break
        assert patched, "Failed to locate 128-bit 466B G<=2^8 point for Case 10"
        (d10 / "data" / "wotsc_hybrid_pareto_certified.json").write_text(json.dumps(p10, indent=2), encoding="utf-8")
        update_sha256sums(d10)
        assert_rejected("10. Premature-pruning regression at 128-bit 466B G<=2^8 (261 ops > 259)", run_verifier(d10))

        # Case 11: Inflate a Quantum QROM EUF-CMA bit bound upward by +1 bit (+100 centibits) in JSON
        d11 = clone_repo_to_temp(tmp / "c11")
        a11 = json.loads((d11 / "data" / "quantum_euf_cma_accounting.json").read_text(encoding="utf-8"))
        a11["profiles"][16]["b_qrom_tight_cb"] += 100
        a11["profiles"][16]["loss_qrom_tight_cb"] -= 100
        (d11 / "data" / "quantum_euf_cma_accounting.json").write_text(json.dumps(a11, indent=2) + "\n", encoding="utf-8")
        update_sha256sums(d11)
        assert_rejected("11. Inflated Quantum QROM EUF-CMA bit bound (+1 bit / +100 cb)", run_verifier(d11))

        # Case 12: Flip 1 hex nibble in a Bitcoin Core P2MR vector signature (196 B)
        d12 = clone_repo_to_temp(tmp / "c12")
        c12 = json.loads((d12 / "data" / "bitcoin_core_p2mr_vectors.json").read_text(encoding="utf-8"))
        old_sig = c12["positive_vectors"][0]["signature_hex"]
        c12["positive_vectors"][0]["signature_hex"] = old_sig[:10] + ("0" if old_sig[10] != "0" else "1") + old_sig[11:]
        (d12 / "data" / "bitcoin_core_p2mr_vectors.json").write_text(json.dumps(c12, indent=2) + "\n", encoding="utf-8")
        update_sha256sums(d12)
        assert_rejected("12. Mutated 196B WOTS+C signature in data/bitcoin_core_p2mr_vectors.json", run_verifier(d12))

    print("[PASS] Chain 4-Negative: All 12/12 Python adversarial tamper tests passed!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
