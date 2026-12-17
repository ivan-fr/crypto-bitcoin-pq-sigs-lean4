#!/usr/bin/env python3
"""8-Case Automated Adversarial Negative Tamper Suite for Chain 4 (Python Verifier).

Mutates temporary copies of data/*.json, data/SHA256SUMS, Lean sources, and
paper/Bitcoin_PQ_Sigs_Lean4.tex and asserts that verify_btc_pq_json.py REJECTS
every single mutation with a non-zero exit code!
"""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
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
        "p2mr_test_vectors.json",
        "slhdsa_c_stateless_records.json",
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


def main() -> int:
    has_paper = (REPO_DIR / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").exists()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        # Case 1: Tamper SHA256SUMS manifest
        d1 = clone_repo_to_temp(tmp / "c1")
        s1 = (d1 / "data" / "SHA256SUMS").read_text(encoding="utf-8")
        (d1 / "data" / "SHA256SUMS").write_text("0" + s1[1:], encoding="utf-8")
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

        # Case 5: Mutate BIP-360 vbytes_m0 (854 -> 853)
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

        # Case 8: Mutate a verified table number in paper/Bitcoin_PQ_Sigs_Lean4.tex (or dominance count if no paper yet)
        d8 = clone_repo_to_temp(tmp / "c8")
        if has_paper:
            p8 = (d8 / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").read_text(encoding="utf-8")
            (d8 / "paper" / "Bitcoin_PQ_Sigs_Lean4.tex").write_text(
                p8.replace("4,912", "4,911").replace("4912", "4911"), encoding="utf-8"
            )
            assert_rejected("8. Desynchronized LaTeX table value in paper (4,912 -> 4,911)", run_verifier(d8, check_paper=True))
        else:
            j8 = json.loads((d8 / "data" / "wotsc_hybrid_records.json").read_text(encoding="utf-8"))
            j8["pareto_dominance_counts"]["total"] = 782
            (d8 / "data" / "wotsc_hybrid_records.json").write_text(json.dumps(j8, indent=2), encoding="utf-8")
            update_sha256sums(d8)
            assert_rejected("8. Tampered total Pareto dominance count (783 -> 782)", run_verifier(d8))

    print("[PASS] Chain 4-Negative: All 8/8 Python adversarial tamper tests passed!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
