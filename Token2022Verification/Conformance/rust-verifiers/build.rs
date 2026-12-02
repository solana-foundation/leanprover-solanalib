//! Bind the original private sigma module into this test crate without changing its bytes.
//! `run-verifiers.py` authenticates every packaged file against the pinned registry archive.

use std::{env, fs, path::PathBuf};

const SDK_REVISION: &str = "509d67bb656a61f1be121a66afebb4338401ffb0";

fn main() {
    println!("cargo:rerun-if-env-changed=SOLANALIB_SDK_SOURCE_DIR");
    let source =
        PathBuf::from(env::var_os("SOLANALIB_SDK_SOURCE_DIR").expect(
            "run run-verifiers.py to authenticate and select the pinned SDK source directory",
        ))
        .canonicalize()
        .expect("SDK source directory");
    assert_eq!(source.file_name().unwrap(), "solana-zk-sdk-8.0.1");
    let vcs = fs::read_to_string(source.join(".cargo_vcs_info.json"))
        .expect("read authenticated SDK package metadata");
    assert!(vcs.contains(SDK_REVISION), "SDK package revision mismatch");
    let entry = source.join("src/sigma_proofs/mod.rs");
    assert!(entry.is_file(), "SDK sigma module is missing");
    println!(
        "cargo:rerun-if-changed={}",
        source.join("src/sigma_proofs").display()
    );
    let binding = format!("#[path = {:?}] pub mod sigma_proofs;\n", entry);
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("sigma_binding.rs"),
        binding,
    )
    .expect("write test module binding");
}
