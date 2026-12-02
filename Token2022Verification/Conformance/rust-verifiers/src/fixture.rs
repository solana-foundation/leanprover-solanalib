//! Shared fixture framing and prover context construction.
//!
//! These helpers do not decide verifier results. The actual pinned SDK verifier supplies
//! every reference observation, including its transcript state after an early error.

use curve25519_dalek::ristretto::RistrettoPoint;
use merlin::Transcript;
use serde::{Deserialize, Serialize};
use solana_zk_sdk::{
    encryption::pedersen::{G, H},
    transcript::TranscriptProtocol,
};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fixture {
    pub id: String,
    pub family: String,
    pub publics: Vec<String>,
    pub proof: String,
    pub cap: String,
    pub g: String,
    pub h: String,
    pub challenges: Vec<String>,
    pub tags: Vec<String>,
}

pub fn initial_transcript(id: &str) -> Transcript {
    let mut transcript = Transcript::new(b"solanalib-zk-verifier-conformance-v1");
    transcript.append_message(b"case-id", id.as_bytes());
    transcript
}

pub fn fixture(
    id: &str,
    family: &str,
    publics: &[RistrettoPoint],
    proof: &[u8],
    cap: u64,
    tags: &[&str],
) -> Fixture {
    Fixture {
        id: id.into(),
        family: family.into(),
        publics: publics
            .iter()
            .map(|p| hex::encode(p.compress().as_bytes()))
            .collect(),
        proof: hex::encode(proof),
        cap: cap.to_string(),
        g: hex::encode(G.compress().as_bytes()),
        h: hex::encode(H.compress().as_bytes()),
        challenges: Vec::new(),
        tags: tags.iter().map(|s| (*s).into()).collect(),
    }
}

pub fn selected_bytes(points: &[RistrettoPoint], indices: &[usize]) -> Vec<u8> {
    indices
        .iter()
        .flat_map(|&i| points[i].compress().to_bytes())
        .collect()
}

pub fn component_bytes(
    points: &[RistrettoPoint],
    handles: usize,
    batched: bool,
    component: usize,
) -> Vec<u8> {
    let mut indices = vec![handles + component];
    for index in 0..handles {
        indices.push(if batched {
            handles + 2 + 2 * index + component
        } else {
            handles + 1 + index
        });
    }
    selected_bytes(points, &indices)
}

/// Prover context through the domain separator for this family, before announcements or batch t.
/// This deliberately does not perform verifier guards: honest formulas exist even when
/// the corresponding verifier will reject a zero public point or announcement.
pub fn context_transcript(
    family: &str,
    id: &str,
    publics: &[RistrettoPoint],
    cap: u64,
) -> Transcript {
    let mut transcript = initial_transcript(id);
    match family {
        "pubkey" => {
            transcript.append_point(b"pubkey", &publics[0].compress());
            transcript.pubkey_proof_domain_separator();
        }
        "zero" => {
            transcript.append_point(b"pubkey", &publics[0].compress());
            transcript.append_message(b"ciphertext", &selected_bytes(publics, &[1, 2]));
            transcript.zero_ciphertext_proof_domain_separator();
        }
        "ct-commitment" => {
            transcript.append_point(b"pubkey", &publics[0].compress());
            transcript.append_message(b"ciphertext", &selected_bytes(publics, &[1, 2]));
            transcript.append_point(b"commitment", &publics[3].compress());
            transcript.ciphertext_commitment_equality_proof_domain_separator();
        }
        "ct-ciphertext" => {
            transcript.append_point(b"first-pubkey", &publics[0].compress());
            transcript.append_point(b"second-pubkey", &publics[1].compress());
            transcript.append_message(b"first-ciphertext", &selected_bytes(publics, &[2, 3]));
            transcript.append_message(b"second-ciphertext", &selected_bytes(publics, &[4, 5]));
            transcript.ciphertext_ciphertext_equality_proof_domain_separator();
        }
        "grouped2" | "grouped3" | "batched2" | "batched3" => {
            let handles = if family.ends_with('2') { 2 } else { 3 };
            let batched = family.starts_with("batched");
            transcript.append_point(b"first-pubkey", &publics[0].compress());
            transcript.append_point(b"second-pubkey", &publics[1].compress());
            if handles == 3 {
                transcript.append_point(b"third-pubkey", &publics[2].compress());
            }
            if batched {
                transcript.append_message(
                    b"grouped-ciphertext-lo",
                    &component_bytes(publics, handles, true, 0),
                );
                transcript.append_message(
                    b"grouped-ciphertext-hi",
                    &component_bytes(publics, handles, true, 1),
                );
                transcript
                    .batched_grouped_ciphertext_validity_proof_domain_separator(handles as u64);
            } else {
                transcript.append_message(
                    b"grouped-ciphertext",
                    &component_bytes(publics, handles, false, 0),
                );
                transcript.grouped_ciphertext_validity_proof_domain_separator(handles as u64);
            }
        }
        "percentage" => {
            transcript.append_point(b"percentage-commitment", &publics[0].compress());
            transcript.append_point(b"delta-commitment", &publics[1].compress());
            transcript.append_point(b"claimed-commitment", &publics[2].compress());
            transcript.append_u64(b"max-value", cap);
            transcript.percentage_with_cap_proof_domain_separator();
        }
        _ => panic!("unknown verifier family {family}"),
    }
    transcript
}
