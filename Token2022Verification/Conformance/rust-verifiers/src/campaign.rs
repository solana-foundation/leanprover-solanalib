//! Seeded input and mutation campaigns over fresh, unchanged SDK constructor calls.
//!
//! The seed determines witnesses, keys, contexts and mutations. The SDK constructors
//! still use their original OsRng calls. Exact replay therefore uses the frozen JSONL
//! bytes, not an assertion that the seed reproduces native constructor randomness.

use crate::{
    fixture::{fixture, initial_transcript},
    sigma_proofs::{
        batched_grouped_ciphertext_validity::{
            BatchedGroupedCiphertext2HandlesValidityProof,
            BatchedGroupedCiphertext3HandlesValidityProof,
        },
        ciphertext_ciphertext_equality::CiphertextCiphertextEqualityProof,
        ciphertext_commitment_equality::CiphertextCommitmentEqualityProof,
        grouped_ciphertext_validity::{
            GroupedCiphertext2HandlesValidityProof, GroupedCiphertext3HandlesValidityProof,
        },
        percentage_with_cap::PercentageWithCapProof,
        pubkey_validity::PubkeyValidityProof,
        zero_ciphertext::ZeroCiphertextProof,
    },
    Fallible, Fixture, FAMILIES,
};
use curve25519_dalek::{ristretto::RistrettoPoint, scalar::Scalar, traits::Identity};
use rand::{rngs::StdRng, RngCore, SeedableRng};
use solana_zk_sdk::encryption::{
    elgamal::{DecryptHandle, ElGamalKeypair, ElGamalPubkey},
    grouped_elgamal::GroupedElGamalCiphertext,
    pedersen::{Pedersen, PedersenOpening, G},
};
use std::{collections::BTreeSet, fs::OpenOptions, io::Write, path::Path};

fn varied_scalar(rng: &mut StdRng, index: usize) -> Scalar {
    match index % 20 {
        0 => Scalar::ZERO,
        1 => Scalar::ONE,
        2 => -Scalar::ONE,
        3 => -Scalar::from(2u64),
        4 => Scalar::from(u64::MAX),
        5 => Scalar::from(u64::MAX) + Scalar::ONE,
        6 => {
            let mut bytes = [0u8; 32];
            bytes[16] = 1;
            Scalar::from_bytes_mod_order(bytes)
        }
        7 => {
            let mut bytes = [0xffu8; 32];
            bytes[31] = 0x0f;
            Scalar::from_bytes_mod_order(bytes)
        }
        _ => Scalar::random(rng),
    }
}

fn varied_u64(rng: &mut StdRng, index: usize) -> u64 {
    match index % 16 {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 255,
        4 => 256,
        5 => u32::MAX as u64,
        6 => u32::MAX as u64 + 1,
        7 => 1u64 << 63,
        8 => u64::MAX - 1,
        9 => u64::MAX,
        _ => rng.next_u64(),
    }
}

fn keypair(rng: &mut StdRng) -> ElGamalKeypair {
    let secret = Scalar::random(rng);
    // These inputs exercise the actual constructor contract: an invertible secret.
    // Public identity failures are supplied independently as explicit mutations.
    ElGamalKeypair::new(
        if secret == Scalar::ZERO {
            Scalar::ONE
        } else {
            secret
        }
        .into(),
    )
}

fn grouped_ciphertext<const N: usize>(
    keys: &[ElGamalPubkey],
    amount: Scalar,
    opening: &PedersenOpening,
) -> GroupedElGamalCiphertext<N> {
    GroupedElGamalCiphertext {
        commitment: Pedersen::with(amount, opening),
        handles: std::array::from_fn(|i| DecryptHandle::new(&keys[i], opening)),
    }
}

fn grouped_publics<const N: usize>(
    keys: &[ElGamalPubkey],
    lo: &GroupedElGamalCiphertext<N>,
    hi: Option<&GroupedElGamalCiphertext<N>>,
) -> Vec<RistrettoPoint> {
    let mut points: Vec<_> = keys.iter().map(|key| *key.get_point()).collect();
    points.push(*lo.commitment.get_point());
    if let Some(hi) = hi {
        points.push(*hi.commitment.get_point());
    }
    for i in 0..N {
        points.push(*lo.handles[i].get_point());
        if let Some(hi) = hi {
            points.push(*hi.handles[i].get_point());
        }
    }
    points
}

/// Construct each baseline with varied, consistent witnesses and the actual native API.
fn constructor(family: &str, id: &str, round: usize, rng: &mut StdRng) -> Fixture {
    let first = keypair(rng);
    let second = keypair(rng);
    // Keep witness-boundary selection independent of the 16 mutation categories.
    let witness_index = round / 16 + 7 * (round % 16);
    let opening = PedersenOpening::new(varied_scalar(rng, witness_index + 3));
    let second_opening = PedersenOpening::new(varied_scalar(rng, witness_index + 11));
    let amount = varied_u64(rng, witness_index);
    let mut transcript = initial_transcript(id);
    let mut cap = 0;
    let mut tags = vec!["native-constructor-origin"];
    let (publics, bytes) = match family {
        "pubkey" => (
            vec![*first.pubkey().get_point()],
            PubkeyValidityProof::new(&first, &mut transcript)
                .to_bytes()
                .to_vec(),
        ),
        "zero" => {
            let opening = if round % 17 == 0 {
                PedersenOpening::new(Scalar::ZERO)
            } else {
                opening
            };
            let ciphertext = first.pubkey().encrypt_with_u64(0, &opening);
            (
                vec![
                    *first.pubkey().get_point(),
                    *ciphertext.commitment.get_point(),
                    *ciphertext.handle.get_point(),
                ],
                ZeroCiphertextProof::new(&first, &ciphertext, &mut transcript)
                    .to_bytes()
                    .to_vec(),
            )
        }
        "ct-commitment" => {
            let second_opening = if round % 13 == 0 {
                PedersenOpening::new(Scalar::ZERO)
            } else {
                second_opening
            };
            let ciphertext = first.pubkey().encrypt_with_u64(amount, &opening);
            let commitment = Pedersen::with(amount, &second_opening);
            (
                vec![
                    *first.pubkey().get_point(),
                    *ciphertext.commitment.get_point(),
                    *ciphertext.handle.get_point(),
                    *commitment.get_point(),
                ],
                CiphertextCommitmentEqualityProof::new(
                    &first,
                    &ciphertext,
                    &commitment,
                    &second_opening,
                    amount,
                    &mut transcript,
                )
                .to_bytes()
                .to_vec(),
            )
        }
        "ct-ciphertext" => {
            let (amount, second_opening) = if round % 19 == 0 {
                tags.push("constructor-zero-second-ciphertext");
                (0, PedersenOpening::new(Scalar::ZERO))
            } else {
                (amount, second_opening)
            };
            let lo = first.pubkey().encrypt_with_u64(amount, &opening);
            let hi = second.pubkey().encrypt_with_u64(amount, &second_opening);
            (
                vec![
                    *first.pubkey().get_point(),
                    *second.pubkey().get_point(),
                    *lo.commitment.get_point(),
                    *lo.handle.get_point(),
                    *hi.commitment.get_point(),
                    *hi.handle.get_point(),
                ],
                CiphertextCiphertextEqualityProof::new(
                    &first,
                    second.pubkey(),
                    &lo,
                    &hi,
                    &second_opening,
                    amount,
                    &mut transcript,
                )
                .to_bytes()
                .to_vec(),
            )
        }
        "grouped2" | "grouped3" | "batched2" | "batched3" => {
            let handles = if family.ends_with('2') { 2 } else { 3 };
            let batched = family.starts_with("batched");
            let mut keys = vec![first.pubkey_owned(), second.pubkey_owned()];
            if handles == 3 {
                keys.push(keypair(rng).pubkey_owned());
            }
            if round % 13 == 0 {
                keys[handles - 1] = ElGamalPubkey::try_from([0u8; 32].as_slice()).unwrap();
                tags.push("constructor-zero-auditor");
            }
            let (opening, second_opening) = if round % 19 == 0 {
                tags.push("constructor-zero-handles");
                (
                    PedersenOpening::new(Scalar::ZERO),
                    PedersenOpening::new(Scalar::ZERO),
                )
            } else {
                (opening, second_opening)
            };
            let amount = varied_scalar(rng, witness_index + 1);
            let high_amount = varied_scalar(rng, witness_index + 7);
            if handles == 2 {
                let lo = grouped_ciphertext::<2>(&keys, amount, &opening);
                let hi = grouped_ciphertext::<2>(&keys, high_amount, &second_opening);
                let publics = grouped_publics(&keys, &lo, batched.then_some(&hi));
                let bytes = if batched {
                    BatchedGroupedCiphertext2HandlesValidityProof::new(
                        &keys[0],
                        &keys[1],
                        &lo,
                        &hi,
                        amount,
                        high_amount,
                        &opening,
                        &second_opening,
                        &mut transcript,
                    )
                    .to_bytes()
                    .to_vec()
                } else {
                    GroupedCiphertext2HandlesValidityProof::new(
                        &keys[0],
                        &keys[1],
                        &lo,
                        amount,
                        &opening,
                        &mut transcript,
                    )
                    .to_bytes()
                    .to_vec()
                };
                (publics, bytes)
            } else {
                let lo = grouped_ciphertext::<3>(&keys, amount, &opening);
                let hi = grouped_ciphertext::<3>(&keys, high_amount, &second_opening);
                let publics = grouped_publics(&keys, &lo, batched.then_some(&hi));
                let bytes = if batched {
                    BatchedGroupedCiphertext3HandlesValidityProof::new(
                        &keys[0],
                        &keys[1],
                        &keys[2],
                        &lo,
                        &hi,
                        amount,
                        high_amount,
                        &opening,
                        &second_opening,
                        &mut transcript,
                    )
                    .to_bytes()
                    .to_vec()
                } else {
                    GroupedCiphertext3HandlesValidityProof::new(
                        &keys[0],
                        &keys[1],
                        &keys[2],
                        &lo,
                        amount,
                        &opening,
                        &mut transcript,
                    )
                    .to_bytes()
                    .to_vec()
                };
                (publics, bytes)
            }
        }
        "percentage" => {
            cap = varied_u64(rng, witness_index + 3);
            let equality = round % 2 == 1;
            if equality && cap == 0 {
                cap = 1;
            }
            let percentage_amount = if equality { cap - 1 } else { cap };
            let delta_amount = varied_u64(rng, witness_index + 11);
            let claimed_amount = if equality {
                delta_amount
            } else {
                delta_amount.wrapping_add(1)
            };
            let claimed_opening = PedersenOpening::new(varied_scalar(rng, witness_index + 17));
            let percentage = Pedersen::with(percentage_amount, &opening);
            let delta = Pedersen::with(delta_amount, &second_opening);
            let claimed = Pedersen::with(claimed_amount, &claimed_opening);
            tags.push(if equality {
                "constructor-percentage-equality"
            } else {
                "constructor-percentage-max"
            });
            (
                vec![
                    *percentage.get_point(),
                    *delta.get_point(),
                    *claimed.get_point(),
                ],
                PercentageWithCapProof::new(
                    &percentage,
                    &opening,
                    percentage_amount,
                    &delta,
                    &second_opening,
                    delta_amount,
                    &claimed,
                    &claimed_opening,
                    cap,
                    &mut transcript,
                )
                .to_bytes()
                .to_vec(),
            )
        }
        _ => unreachable!("campaign family is fixed"),
    };
    fixture(id, family, &publics, &bytes, cap, &tags)
}

fn id(seed: u64, family: &str, index: usize, parser: bool) -> String {
    let mut value = format!(
        "campaign-{seed:016x}-{}-{family}-{index:06}",
        if parser { "parser" } else { "verify" }
    );
    // Vary actual initial-transcript bytes, including UTF-8 and embedded control bytes.
    match index % 6 {
        0 => value.push_str("-context"),
        1 => value.push_str("-context-\0-\n"),
        2 => value.push_str("-contexte-é"),
        3 => value.push_str("-λ-context"),
        4 => value.push_str(&"x".repeat(1 + index % 127)),
        _ => (),
    }
    value
}

fn raw_point_bytes(rng: &mut StdRng, variant: usize) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    match variant % 8 {
        0 => bytes.fill(0xff),
        1 => {
            bytes.fill(0xff);
            bytes[0] = 0xed;
            bytes[31] = 0x7f;
        }
        2 => {
            bytes.fill(0xff);
            bytes[0] = 0xec;
            bytes[31] = 0x7f;
        }
        3 => bytes[0] = 1,
        4 => bytes[31] = 0x80,
        5 => {
            bytes.fill(0xaa);
        }
        6 => {
            bytes.fill(0x55);
        }
        _ => rng.fill_bytes(&mut bytes),
    }
    bytes
}

fn replace_field(case: &mut Fixture, position: usize, bytes: [u8; 32]) {
    crate::replace_chunk(case, position, bytes);
    case.tags
        .push(format!("mutation-bytes:{position}:{}", hex::encode(bytes)));
}

fn verifier_mutation(case: &mut Fixture, round: usize, rng: &mut StdRng) {
    let shape = crate::shape(&case.family);
    let position_round = round / 16;
    let ann = position_round % shape.announcements.len();
    let scalar = position_round % shape.scalars.len();
    let public = position_round % case.publics.len();
    let kind = match round % 16 {
        0..=3 => "unmodified-constructor",
        4 => {
            case.publics[public] = hex::encode([0u8; 32]);
            case.tags.push(format!("mutated-public:{public}"));
            "public-identity"
        }
        5 => {
            replace_field(case, shape.announcements[ann], [0u8; 32]);
            case.tags.push(format!("mutated-announcement:{ann}"));
            "announcement-identity"
        }
        6 => {
            replace_field(
                case,
                shape.announcements[ann],
                raw_point_bytes(rng, position_round / shape.announcements.len()),
            );
            case.tags.push(format!("mutated-announcement:{ann}"));
            "announcement-encoding-boundary"
        }
        7 => {
            let mut raw = [0u8; 32];
            rng.fill_bytes(&mut raw);
            replace_field(case, shape.announcements[ann], raw);
            case.tags.push(format!("mutated-announcement:{ann}"));
            "announcement-random-bytes"
        }
        8 => {
            let value = varied_scalar(rng, (position_round / shape.scalars.len()) % 8);
            replace_field(case, shape.scalars[scalar], value.to_bytes());
            case.tags.push(format!("mutated-scalar:{scalar}"));
            "canonical-scalar-boundary"
        }
        9 => {
            replace_field(case, shape.scalars[scalar], Scalar::random(rng).to_bytes());
            case.tags.push(format!("mutated-scalar:{scalar}"));
            "canonical-scalar-random"
        }
        10 => {
            case.publics[public] = hex::encode((Scalar::random(rng) * G).compress().as_bytes());
            case.tags.push(format!("mutated-public:{public}"));
            "public-replacement"
        }
        11 => {
            replace_field(
                case,
                shape.announcements[ann],
                (Scalar::random(rng) * G).compress().to_bytes(),
            );
            case.tags.push(format!("mutated-announcement:{ann}"));
            "announcement-valid-replacement"
        }
        12 => {
            if case.family == "percentage" {
                let cap: u64 = case.cap.parse().unwrap();
                case.cap = (cap ^ (1u64 << (position_round % 64))).to_string();
                "cap-bit-flip"
            } else {
                case.publics[public] =
                    hex::encode((-crate::point(&case.publics[public])).compress().as_bytes());
                case.tags.push(format!("mutated-public:{public}"));
                "public-negation"
            }
        }
        13 => {
            case.id.push_str("-changed-after-proof-construction");
            "transcript-context-change"
        }
        14 => {
            if position_round % 2 == 0 {
                case.publics[shape.public_guards[0]] = hex::encode([0u8; 32]);
                replace_field(case, shape.announcements[0], [0xff; 32]);
                "public-guard-and-malformed-announcement"
            } else {
                let last = *shape.announcement_guards.last().unwrap();
                if last > 0 {
                    replace_field(case, shape.announcements[0], [0xff; 32]);
                    replace_field(case, shape.announcements[last], [0u8; 32]);
                    "malformed-announcement-and-later-guard"
                } else if shape.announcements.len() > 1 {
                    replace_field(case, shape.announcements[0], [0u8; 32]);
                    replace_field(case, shape.announcements[1], [0xff; 32]);
                    "announcement-guard-and-malformed-later-announcement"
                } else {
                    replace_field(case, shape.announcements[0], [0u8; 32]);
                    replace_field(case, shape.scalars[0], Scalar::random(rng).to_bytes());
                    "announcement-guard-before-algebraic-mutation"
                }
            }
        }
        15 => {
            for position in shape.scalars {
                replace_field(case, *position, Scalar::random(rng).to_bytes());
            }
            "all-canonical-scalars-random"
        }
        _ => unreachable!(),
    };
    case.tags.push(format!("campaign-kind:{kind}"));
}

fn parser_mutation(case: &mut Fixture, round: usize, rng: &mut StdRng) {
    let shape = crate::shape(&case.family);
    if round % 4 == 3 {
        let mut bytes = hex::decode(&case.proof).unwrap();
        let width = bytes.len();
        let lengths = [0, 1, 31, 32, width - 1, width + 1, width - 32, width + 32];
        bytes.resize(lengths[(round / 4) % lengths.len()], 0xa5);
        case.tags
            .push(format!("mutated-proof-length:{}", bytes.len()));
        case.proof = hex::encode(bytes);
        case.tags.push("campaign-kind:proof-length".into());
    } else {
        let ordinal = (round / 4) % shape.scalars.len();
        let mut bytes = (-Scalar::ONE).to_bytes();
        bytes[0] += 1; // exactly the scalar order, without constructing an invalid Scalar.
        match (round / (4 * shape.scalars.len())) % 6 {
            0 => (),
            1 => bytes[0] += 1,
            2 => {
                bytes.fill(0);
                bytes[31] = 0x80;
            }
            3 => bytes.fill(0xff),
            4 => {
                rng.fill_bytes(&mut bytes);
                bytes[31] |= 0x80;
            }
            _ => {
                rng.fill_bytes(&mut bytes);
                bytes[31] = 0x70;
            }
        }
        replace_field(case, shape.scalars[ordinal], bytes);
        case.tags.push(format!("mutated-scalar:{ordinal}"));
        if round % 4 == 2 {
            case.publics[shape.public_guards[0]] =
                hex::encode(RistrettoPoint::identity().compress().as_bytes());
            case.tags
                .push("campaign-kind:scalar-parser-before-public-guard".into());
        } else {
            case.tags.push("campaign-kind:noncanonical-scalar".into());
        }
    }
    assert!(
        crate::parse_proof(case).is_err(),
        "parser campaign must fail before verify"
    );
}

pub fn generate(
    path: &Path,
    regressions: &Path,
    seed: u64,
    verifier_cases: usize,
    parser_cases: usize,
) -> Fallible<()> {
    let mut cases = crate::read_fixtures(regressions)?;
    if cases.len() != 138 {
        return Err("the frozen regression corpus must contain 138 cases".into());
    }
    let mut rng = StdRng::seed_from_u64(seed);
    for parser in [false, true] {
        let count = if parser { parser_cases } else { verifier_cases };
        for index in 0..count {
            let family = FAMILIES[index % FAMILIES.len()];
            let round = index / FAMILIES.len();
            let id = id(seed, family, index, parser);
            let mut case = constructor(family, &id, round, &mut rng);
            case.tags.push("campaign".into());
            case.tags.push(format!("campaign-seed:{seed}"));
            if parser {
                parser_mutation(&mut case, round, &mut rng);
            } else {
                verifier_mutation(&mut case, round, &mut rng);
                assert!(
                    crate::parse_proof(&case).is_ok(),
                    "verifier campaign must contain parsed proofs"
                );
            }
            case.challenges = crate::transcript_recording::verifier_tape(&case);
            cases.push(case);
        }
    }
    let mut ids = BTreeSet::new();
    let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
    for case in &cases {
        assert!(ids.insert(case.id.clone()), "duplicate campaign case");
        serde_json::to_writer(&mut file, case)?;
        writeln!(file)?;
    }
    println!("Frozen {} regressions + {verifier_cases} verifier cases + {parser_cases} parser cases; seed {seed}.", 138);
    Ok(())
}
