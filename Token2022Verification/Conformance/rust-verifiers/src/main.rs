//! Native reference observations from the unchanged sigma verifier bodies in the pinned SDK.
//!
//! The SDK keeps `sigma_proofs` private. This test-only module binding makes those original
//! files callable while retaining SDK encryption/transcript types and dependencies. It is
//! not a copy of the verifier algorithms and does not change visibility in the source crate.

pub use solana_zk_sdk::{encryption, errors, transcript, TRANSCRIPT_DOMAIN};
include!(concat!(env!("OUT_DIR"), "/sigma_binding.rs"));

mod advanced_fixtures;
mod basic_fixtures;
mod campaign;
mod fixture;
mod transcript_recording;

pub use fixture::{initial_transcript, Fixture};

use curve25519_dalek::{
    ristretto::{CompressedRistretto, RistrettoPoint},
    scalar::Scalar,
};
use encryption::{
    elgamal::{ElGamalCiphertext, ElGamalPubkey},
    grouped_elgamal::GroupedElGamalCiphertext,
    pedersen::{PedersenCommitment, G, H},
};
use serde::{Deserialize, Serialize};
use sigma_proofs::{
    batched_grouped_ciphertext_validity::{
        BatchedGroupedCiphertext2HandlesValidityProof,
        BatchedGroupedCiphertext3HandlesValidityProof,
    },
    ciphertext_ciphertext_equality::CiphertextCiphertextEqualityProof,
    ciphertext_commitment_equality::CiphertextCommitmentEqualityProof,
    errors::SigmaProofVerificationError,
    grouped_ciphertext_validity::{
        GroupedCiphertext2HandlesValidityProof, GroupedCiphertext3HandlesValidityProof,
    },
    percentage_with_cap::PercentageWithCapProof,
    pubkey_validity::PubkeyValidityProof,
    zero_ciphertext::ZeroCiphertextProof,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fs::{self, OpenOptions},
    io::{self, Write},
    path::Path,
};

type Fallible<T> = Result<T, Box<dyn Error>>;

const FAMILIES: [&str; 9] = [
    "pubkey",
    "zero",
    "ct-commitment",
    "ct-ciphertext",
    "grouped2",
    "grouped3",
    "batched2",
    "batched3",
    "percentage",
];

pub fn point(encoded: &str) -> RistrettoPoint {
    CompressedRistretto(
        hex::decode(encoded)
            .expect("point hex")
            .try_into()
            .expect("32-byte point"),
    )
    .decompress()
    .expect("fixture public point must decode")
}

pub fn chunks(encoded: &str) -> Vec<[u8; 32]> {
    let bytes = hex::decode(encoded).expect("proof hex");
    assert_eq!(bytes.len() % 32, 0, "whole serialized proof chunks");
    bytes
        .chunks_exact(32)
        .map(|b| b.try_into().unwrap())
        .collect()
}

struct Shape {
    public_guards: &'static [usize],
    announcements: &'static [usize],
    announcement_guards: &'static [usize],
    scalars: &'static [usize],
}

fn shape(family: &str) -> Shape {
    match family {
        "pubkey" => Shape {
            public_guards: &[0],
            announcements: &[0],
            announcement_guards: &[0],
            scalars: &[1],
        },
        "zero" => Shape {
            public_guards: &[0, 1, 2],
            announcements: &[0, 1],
            announcement_guards: &[0],
            scalars: &[2],
        },
        "ct-commitment" => Shape {
            public_guards: &[0, 1, 2, 3],
            announcements: &[0, 1, 2],
            announcement_guards: &[0, 1, 2],
            scalars: &[3, 4, 5],
        },
        "ct-ciphertext" => Shape {
            public_guards: &[0, 1, 2, 3],
            announcements: &[0, 1, 2, 3],
            announcement_guards: &[0, 1, 2, 3],
            scalars: &[4, 5, 6],
        },
        "grouped2" | "batched2" => Shape {
            public_guards: if family == "grouped2" {
                &[0, 2]
            } else {
                &[0, 2, 3]
            },
            announcements: &[0, 1, 2],
            announcement_guards: &[0, 1],
            scalars: &[3, 4],
        },
        "grouped3" | "batched3" => Shape {
            public_guards: if family == "grouped3" {
                &[0, 1, 3]
            } else {
                &[0, 1, 3, 4]
            },
            announcements: &[0, 1, 2, 3],
            announcement_guards: &[0, 1, 2],
            scalars: &[4, 5],
        },
        "percentage" => Shape {
            public_guards: &[0, 1, 2],
            announcements: &[0, 3, 4],
            announcement_guards: &[0, 1, 2],
            scalars: &[1, 2, 5, 6, 7],
        },
        _ => panic!("unknown verifier family {family}"),
    }
}

fn sdk_fixture(family: &str, id: &str) -> Fixture {
    match family {
        "pubkey" | "zero" | "ct-commitment" | "ct-ciphertext" => {
            basic_fixtures::sdk_fixture(family, id)
        }
        _ => advanced_fixtures::sdk_fixture(family, id),
    }
}

fn replace_chunk(fixture: &mut Fixture, position: usize, chunk: [u8; 32]) {
    let mut bytes = hex::decode(&fixture.proof).unwrap();
    bytes[position * 32..(position + 1) * 32].copy_from_slice(&chunk);
    fixture.proof = hex::encode(bytes);
}

fn generate(path: &Path) -> Fallible<()> {
    // This nonzero encoding passes the compressed-identity guard and fails decompression.
    assert!(CompressedRistretto([0xff; 32]).decompress().is_none());
    let mut cases = Vec::new();
    for family in FAMILIES {
        cases.push(sdk_fixture(family, &format!("{family}-sdk-constructor")));
        let shape = shape(family);
        for &position in shape.public_guards {
            let tag = format!("public-identity:{position}");
            let mut case = sdk_fixture(family, &format!("{family}-public-identity-{position}"));
            case.publics[position] = hex::encode([0u8; 32]);
            case.tags = vec![tag];
            cases.push(case);
        }
        for (ordinal, &position) in shape.announcements.iter().enumerate() {
            let mut case =
                sdk_fixture(family, &format!("{family}-announcement-identity-{ordinal}"));
            replace_chunk(&mut case, position, [0u8; 32]);
            case.tags = vec![format!("announcement-identity:{ordinal}")];
            if !shape.announcement_guards.contains(&ordinal) {
                case.tags.push("unguarded-announcement-identity".into());
            }
            cases.push(case);
        }
        for (ordinal, &position) in shape.announcements.iter().enumerate() {
            let mut case = sdk_fixture(
                family,
                &format!("{family}-malformed-announcement-{ordinal}"),
            );
            replace_chunk(&mut case, position, [0xff; 32]);
            case.tags = vec![format!("malformed-announcement:{ordinal}")];
            cases.push(case);
        }
        for (ordinal, &position) in shape.scalars.iter().enumerate() {
            let mut case = sdk_fixture(family, &format!("{family}-scalar-mutation-{ordinal}"));
            let scalar = Scalar::from_canonical_bytes(chunks(&case.proof)[position]).unwrap();
            replace_chunk(&mut case, position, (scalar + Scalar::ONE).to_bytes());
            case.tags = vec![format!("scalar-mutation:{ordinal}")];
            cases.push(case);
        }
    }
    cases.extend(basic_fixtures::special_fixtures());
    cases.extend(advanced_fixtures::special_fixtures());
    let mut ids = BTreeSet::new();
    let mut output = OpenOptions::new().write(true).create_new(true).open(path)?;
    for case in &mut cases {
        assert!(
            ids.insert(case.id.clone()),
            "duplicate generated case {}",
            case.id
        );
        case.challenges = transcript_recording::verifier_tape(case);
        serde_json::to_writer(&mut output, case)?;
        writeln!(output)?;
    }
    println!(
        "Generated {} fixtures; SDK constructor randomness is frozen in this file.",
        cases.len()
    );
    Ok(())
}

fn read_fixtures(path: &Path) -> Fallible<Vec<Fixture>> {
    let mut ids = BTreeSet::new();
    let mut result = Vec::new();
    for line in fs::read_to_string(path)?.lines() {
        let case: Fixture = serde_json::from_str(line)?;
        if case.id.is_empty() || !ids.insert(case.id.clone()) {
            return Err(format!("empty or duplicate fixture ID {}", case.id).into());
        }
        if !FAMILIES.contains(&case.family.as_str()) {
            return Err(format!("unknown fixture family {}", case.family).into());
        }
        if case.g != hex::encode(G.compress().as_bytes())
            || case.h != hex::encode(H.compress().as_bytes())
        {
            return Err(format!(
                "{}: fixture generators differ from actual SDK constants",
                case.id
            )
            .into());
        }
        result.push(case);
    }
    if result.is_empty() {
        return Err("no fixtures".into());
    }
    Ok(result)
}

enum ParsedProof {
    Pubkey(PubkeyValidityProof),
    Zero(ZeroCiphertextProof),
    Commitment(CiphertextCommitmentEqualityProof),
    Ciphertext(CiphertextCiphertextEqualityProof),
    Grouped2(GroupedCiphertext2HandlesValidityProof),
    Grouped3(GroupedCiphertext3HandlesValidityProof),
    Batched2(BatchedGroupedCiphertext2HandlesValidityProof),
    Batched3(BatchedGroupedCiphertext3HandlesValidityProof),
    Percentage(PercentageWithCapProof),
}

/// Keep source parsing separate from calls receiving an already parsed proof.
fn parse_proof(case: &Fixture) -> Result<ParsedProof, SigmaProofVerificationError> {
    let bytes = hex::decode(&case.proof).expect("fixture proof hex");
    match case.family.as_str() {
        "pubkey" => PubkeyValidityProof::from_bytes(&bytes)
            .map(ParsedProof::Pubkey)
            .map_err(|e| e.0),
        "zero" => ZeroCiphertextProof::from_bytes(&bytes)
            .map(ParsedProof::Zero)
            .map_err(|e| e.0),
        "ct-commitment" => CiphertextCommitmentEqualityProof::from_bytes(&bytes)
            .map(ParsedProof::Commitment)
            .map_err(|e| e.0),
        "ct-ciphertext" => CiphertextCiphertextEqualityProof::from_bytes(&bytes)
            .map(ParsedProof::Ciphertext)
            .map_err(|e| e.0),
        "grouped2" => GroupedCiphertext2HandlesValidityProof::from_bytes(&bytes)
            .map(ParsedProof::Grouped2)
            .map_err(|e| e.0),
        "grouped3" => GroupedCiphertext3HandlesValidityProof::from_bytes(&bytes)
            .map(ParsedProof::Grouped3)
            .map_err(|e| e.0),
        "batched2" => BatchedGroupedCiphertext2HandlesValidityProof::from_bytes(&bytes)
            .map(ParsedProof::Batched2)
            .map_err(|e| e.0),
        "batched3" => BatchedGroupedCiphertext3HandlesValidityProof::from_bytes(&bytes)
            .map(ParsedProof::Batched3)
            .map_err(|e| e.0),
        "percentage" => PercentageWithCapProof::from_bytes(&bytes)
            .map(ParsedProof::Percentage)
            .map_err(|e| e.0),
        _ => unreachable!("fixture framing checked family"),
    }
}

fn native_verify(
    proof: ParsedProof,
    case: &Fixture,
    transcript: &mut merlin::Transcript,
) -> Result<(), SigmaProofVerificationError> {
    let points: Vec<_> = case.publics.iter().map(|p| point(p)).collect();
    let key = |index: usize| {
        ElGamalPubkey::try_from(points[index].compress().as_bytes().as_slice()).unwrap()
    };
    let ciphertext = |c: usize, d: usize| {
        ElGamalCiphertext::from_bytes(&fixture::selected_bytes(&points, &[c, d])).unwrap()
    };
    let commitment = |index: usize| PedersenCommitment::new(points[index]);
    // No verifier equations or guard decisions are duplicated here. Each arm calls the
    // actual unchanged source method, retaining the same transcript object after return.
    match proof {
        ParsedProof::Pubkey(proof) => proof.verify(&key(0), transcript).map_err(|e| e.0),
        ParsedProof::Zero(proof) => proof
            .verify(&key(0), &ciphertext(1, 2), transcript)
            .map_err(|e| e.0),
        ParsedProof::Commitment(proof) => proof
            .verify(&key(0), &ciphertext(1, 2), &commitment(3), transcript)
            .map_err(|e| e.0),
        ParsedProof::Ciphertext(proof) => proof
            .verify(
                &key(0),
                &key(1),
                &ciphertext(2, 3),
                &ciphertext(4, 5),
                transcript,
            )
            .map_err(|e| e.0),
        ParsedProof::Grouped2(proof) => proof
            .verify(
                &key(0),
                &key(1),
                &GroupedElGamalCiphertext::<2>::from_bytes(&fixture::component_bytes(
                    &points, 2, false, 0,
                ))
                .unwrap(),
                transcript,
            )
            .map_err(|e| e.0),
        ParsedProof::Grouped3(proof) => proof
            .verify(
                &key(0),
                &key(1),
                &key(2),
                &GroupedElGamalCiphertext::<3>::from_bytes(&fixture::component_bytes(
                    &points, 3, false, 0,
                ))
                .unwrap(),
                transcript,
            )
            .map_err(|e| e.0),
        ParsedProof::Batched2(proof) => proof
            .verify(
                &key(0),
                &key(1),
                &GroupedElGamalCiphertext::<2>::from_bytes(&fixture::component_bytes(
                    &points, 2, true, 0,
                ))
                .unwrap(),
                &GroupedElGamalCiphertext::<2>::from_bytes(&fixture::component_bytes(
                    &points, 2, true, 1,
                ))
                .unwrap(),
                transcript,
            )
            .map_err(|e| e.0),
        ParsedProof::Batched3(proof) => proof
            .verify(
                &key(0),
                &key(1),
                &key(2),
                &GroupedElGamalCiphertext::<3>::from_bytes(&fixture::component_bytes(
                    &points, 3, true, 0,
                ))
                .unwrap(),
                &GroupedElGamalCiphertext::<3>::from_bytes(&fixture::component_bytes(
                    &points, 3, true, 1,
                ))
                .unwrap(),
                transcript,
            )
            .map_err(|e| e.0),
        ParsedProof::Percentage(proof) => proof
            .verify(
                &commitment(0),
                &commitment(1),
                &commitment(2),
                case.cap.parse().expect("u64 cap"),
                transcript,
            )
            .map_err(|e| e.0),
    }
}

fn normalized(result: &Result<(), SigmaProofVerificationError>) -> &'static str {
    match result {
        Ok(()) => "ok",
        Err(SigmaProofVerificationError::IdentityPoint) => "identity",
        Err(SigmaProofVerificationError::Transcript(_)) => "transcript",
        Err(SigmaProofVerificationError::Deserialization) => "deserialization",
        Err(SigmaProofVerificationError::AlgebraicRelation) => "algebraic",
        Err(SigmaProofVerificationError::MultiscalarMul) => "multiscalar",
    }
}

fn final_probe(transcript: &mut merlin::Transcript) -> String {
    let mut bytes = [0u8; 32];
    transcript.challenge_bytes(b"conformance-final-probe", &mut bytes);
    hex::encode(bytes)
}

fn write_observation(value: &impl Serialize) -> Fallible<()> {
    let mut stdout = io::stdout().lock();
    serde_json::to_writer(&mut stdout, value)?;
    writeln!(stdout)?;
    Ok(())
}

fn observe(path: &Path) -> Fallible<()> {
    for case in read_fixtures(path)? {
        let mut transcript = initial_transcript(&case.id);
        let (stage, result) = match parse_proof(&case) {
            Ok(proof) => ("verify", native_verify(proof, &case, &mut transcript)),
            Err(error) => ("parser", Err(error)),
        };
        write_observation(&serde_json::json!({
            "id": case.id,
            "stage": stage,
            "result": normalized(&result),
            "rust_error": result.as_ref().err().map(|e| format!("{e:?}")),
            "probe": final_probe(&mut transcript),
        }))?;
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Event {
    kind: String,
    label: String,
    data: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LeanObservation {
    id: String,
    stage: String,
    result: String,
    events: Vec<Event>,
    tape_exhausted: bool,
    challenges_used: usize,
}

/// The Merlin interface requires static labels. These finite test inputs are retained for
/// the process lifetime; no production SDK source or lifetime is changed.
fn label_bytes(hexadecimal: &str) -> Fallible<&'static [u8]> {
    let bytes = hex::decode(hexadecimal)?;
    if bytes.len() > 128 {
        return Err("unexpectedly long transcript label".into());
    }
    Ok(Box::leak(bytes.into_boxed_slice()))
}

fn replay(fixture_path: &Path, lean_path: &Path) -> Fallible<()> {
    let mut fixtures: BTreeMap<_, _> = read_fixtures(fixture_path)?
        .into_iter()
        .map(|case| (case.id.clone(), case))
        .collect();
    for line in fs::read_to_string(lean_path)?.lines() {
        let row: LeanObservation = serde_json::from_str(line)?;
        let case = fixtures
            .remove(&row.id)
            .ok_or_else(|| format!("unexpected or duplicate Lean case {}", row.id))?;
        if row.tape_exhausted {
            return Err(format!("{}: challenge tape underflow", row.id).into());
        }
        let mut transcript = initial_transcript(&row.id);
        let mut next_challenge = 0;
        for event in &row.events {
            let label = label_bytes(&event.label)?;
            let data = hex::decode(&event.data)?;
            match event.kind.as_str() {
                "append" => transcript.append_message(label, &data),
                "challenge" => {
                    let mut actual = [0u8; 64];
                    transcript.challenge_bytes(label, &mut actual);
                    let expected = case
                        .challenges
                        .get(next_challenge)
                        .ok_or_else(|| format!("{}: unexpected extra challenge", row.id))?;
                    if actual.as_slice() != data || hex::encode(actual) != *expected {
                        return Err(format!(
                            "{}: challenge {} disagrees with actual Merlin",
                            row.id, next_challenge
                        )
                        .into());
                    }
                    next_challenge += 1;
                }
                _ => {
                    return Err(
                        format!("{}: unknown transcript event {}", row.id, event.kind).into(),
                    )
                }
            }
        }
        if next_challenge != row.challenges_used || next_challenge != case.challenges.len() {
            return Err(format!("{}: challenge consumption count disagrees", row.id).into());
        }
        write_observation(&serde_json::json!({
            "id": row.id, "stage": row.stage, "result": row.result,
            "probe": final_probe(&mut transcript),
            "events": row.events.len(), "challenges": next_challenge,
        }))?;
    }
    if !fixtures.is_empty() {
        return Err("missing Lean observations".into());
    }
    Ok(())
}

fn main() -> Fallible<()> {
    let args: Vec<_> = std::env::args_os().collect();
    match args.get(1).and_then(|s| s.to_str()) {
        Some("generate") if args.len() == 3 => generate(Path::new(&args[2])),
        Some("campaign") if args.len() == 7 => campaign::generate(
            Path::new(&args[2]), Path::new(&args[3]),
            args[4].to_str().ok_or("seed must be UTF-8")?.parse()?,
            args[5].to_str().ok_or("verifier count must be UTF-8")?.parse()?,
            args[6].to_str().ok_or("parser count must be UTF-8")?.parse()?,
        ),
        Some("observe") if args.len() == 3 => observe(Path::new(&args[2])),
        Some("replay") if args.len() == 4 => replay(Path::new(&args[2]), Path::new(&args[3])),
        _ => Err("usage: generate|observe FIXTURES; replay FIXTURES LEAN-OBSERVATIONS; campaign OUTPUT REGRESSIONS SEED VERIFIER-COUNT PARSER-COUNT".into()),
    }
}
