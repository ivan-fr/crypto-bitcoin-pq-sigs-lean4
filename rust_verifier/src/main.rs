#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use btc_pq_sigs_verifier::{
    hex_decode, hex_decode_32, verify_bip360_economics_json,
    verify_bitcoin_core_p2mr_vectors_json, verify_p2mr_test_vectors_json,
    verify_p2mr_wotsc_witness,
};

fn resolve_repo_root(explicit: Option<&str>) -> PathBuf {
    if let Some(p) = explicit {
        return PathBuf::from(p);
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    if cwd.join("data").join("bitcoin_core_p2mr_vectors.json").exists() {
        return cwd;
    }
    if let Some(parent) = cwd.parent() {
        if parent
            .join("data")
            .join("bitcoin_core_p2mr_vectors.json")
            .exists()
        {
            return parent.to_path_buf();
        }
    }
    cwd
}

fn run_verify_vectors(repo_root: &Path) -> Result<(), String> {
    let data_dir = repo_root.join("data");

    let core_path = data_dir.join("bitcoin_core_p2mr_vectors.json");
    let core_src = fs::read_to_string(&core_path)
        .map_err(|e| format!("failed to read {}: {e}", core_path.display()))?;
    let (n_pos, n_neg) = verify_bitcoin_core_p2mr_vectors_json(&core_src)
        .map_err(|e| format!("bitcoin_core_p2mr_vectors.json: {e}"))?;
    println!(
        "[PASS] Rust-1: Verified {n_pos}/{n_pos} end-to-end Bitcoin Core BIP-360 P2MR WOTS+C/XMSS vectors + {n_neg}/{n_neg} negative tamper vectors."
    );

    let p2mr_path = data_dir.join("p2mr_test_vectors.json");
    let p2mr_src = fs::read_to_string(&p2mr_path)
        .map_err(|e| format!("failed to read {}: {e}", p2mr_path.display()))?;
    let (n_cavp, n_b350, n_iop, n_signed) = verify_p2mr_test_vectors_json(&p2mr_src)
        .map_err(|e| format!("p2mr_test_vectors.json: {e}"))?;
    println!(
        "[PASS] Rust-2: Verified {n_cavp} CAVP SHA-256 + {n_b350} BIP-350 Bech32m + {n_iop} BIP-341/360 interop + {n_signed} exact-XOF P2MR vectors."
    );

    let econ_path = data_dir.join("bip360_economics.json");
    let econ_src = fs::read_to_string(&econ_path)
        .map_err(|e| format!("failed to read {}: {e}", econ_path.display()))?;
    let n_econ = verify_bip360_economics_json(&econ_src)
        .map_err(|e| format!("bip360_economics.json: {e}"))?;
    println!(
        "[PASS] Rust-3: Verified all {n_econ}/{n_econ} BIP-141 / BIP-360 P2MR weight, vbytes, and block-throughput rows."
    );

    Ok(())
}

fn run_verify_witness(args: &[String]) -> Result<String, String> {
    if args.len() < 7 || args.len() > 8 {
        return Err(
            "Usage: btc-pq-sigs-verifier verify-witness <spk_hex> <sig_hex> <leaf_script_hex> <control_block_hex> <sighash_hex> [expected_profile_id]"
                .to_string(),
        );
    }
    let spk = hex_decode(&args[2]).map_err(|e| format!("spk_hex: {e}"))?;
    let sig = hex_decode(&args[3]).map_err(|e| format!("sig_hex: {e}"))?;
    let leaf_script = hex_decode(&args[4]).map_err(|e| format!("leaf_script_hex: {e}"))?;
    let control_block = hex_decode(&args[5]).map_err(|e| format!("control_block_hex: {e}"))?;
    let sighash = hex_decode_32(&args[6]).map_err(|e| format!("sighash_hex: {e}"))?;

    let matched = verify_p2mr_wotsc_witness(&spk, &[sig, leaf_script, control_block], &sighash)
        .map_err(|e| format!("{e}"))?;
    if let Some(expected) = args.get(7) {
        if matched != expected {
            return Err(format!(
                "profile mismatch: expected {expected}, verified {matched}"
            ));
        }
    }
    Ok(matched.to_string())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("verify-vectors") => {
            let root = resolve_repo_root(args.get(2).map(String::as_str));
            match run_verify_vectors(&root) {
                Ok(()) => {
                    println!(
                        "[PASS] Chain 5 (Zero-Dependency Rust Verifier) COMPLETE: 100% bit-for-bit verification succeeded."
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("[FAIL] {e}");
                    ExitCode::FAILURE
                }
            }
        }
        Some("verify-witness") => match run_verify_witness(&args) {
            Ok(profile) => {
                println!("OK {profile}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("ERR {e}");
                ExitCode::FAILURE
            }
        },
        _ => {
            eprintln!("Usage:");
            eprintln!("  btc-pq-sigs-verifier verify-vectors [repo_root]");
            eprintln!("  btc-pq-sigs-verifier verify-witness <spk_hex> <sig_hex> <leaf_script_hex> <control_block_hex> <sighash_hex> [expected_profile_id]");
            ExitCode::FAILURE
        }
    }
}
