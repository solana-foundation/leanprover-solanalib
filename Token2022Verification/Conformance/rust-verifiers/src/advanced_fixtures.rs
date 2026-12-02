//! Constructor and prescribed-randomness fixtures for the grouped and percentage proofs.
//!
//! The SDK constructors remain unmodified. Prescribed randomness is encoded using their
//! published formulas, including their unconditional prover transcript path when a verifier
//! rejects an identity announcement before requesting the corresponding challenge.

use crate::{
    fixture::{context_transcript, fixture, initial_transcript, Fixture},
    sigma_proofs::{
        batched_grouped_ciphertext_validity::{
            BatchedGroupedCiphertext2HandlesValidityProof,
            BatchedGroupedCiphertext3HandlesValidityProof,
        },
        grouped_ciphertext_validity::{
            GroupedCiphertext2HandlesValidityProof, GroupedCiphertext3HandlesValidityProof,
        },
        percentage_with_cap::PercentageWithCapProof,
    },
};
use curve25519_dalek::{ristretto::RistrettoPoint, scalar::Scalar, traits::Identity};
use solana_zk_sdk::{
    encryption::{
        elgamal::ElGamalPubkey,
        grouped_elgamal::GroupedElGamalCiphertext,
        pedersen::{Pedersen, PedersenOpening, G, H},
    },
    transcript::TranscriptProtocol,
};

const PERCENTAGE_CAP: u64 = 41;
const GROUPED_ANNOUNCEMENT_LABELS: [&[u8]; 4] = [b"Y_0", b"Y_1", b"Y_2", b"Y_3"];

/// Generate a new SDK constructor proof under the transcript identifier for this case.
pub fn sdk_fixture(family: &str, id: &str) -> Fixture {
    if family == "percentage" {
        return percentage_sdk_fixture(id, false);
    }

    let (handles, batched) = grouped_shape(family);
    let keys = key_points(handles, false);
    let amounts = [Scalar::from(17u64), Scalar::from(29u64)];
    let openings = [Scalar::from(7u64), Scalar::from(11u64)];
    let publics = grouped_publics(&keys, amounts, openings, batched);
    let pubkeys: Vec<_> = keys.iter().map(pubkey).collect();
    let opening_lo = PedersenOpening::new(openings[0]);
    let opening_hi = PedersenOpening::new(openings[1]);
    let mut transcript = initial_transcript(id);

    let proof = match family {
        "grouped2" => GroupedCiphertext2HandlesValidityProof::new(
            &pubkeys[0],
            &pubkeys[1],
            &ciphertext::<2>(&publics, false, 0),
            amounts[0],
            &opening_lo,
            &mut transcript,
        )
        .to_bytes()
        .to_vec(),
        "grouped3" => GroupedCiphertext3HandlesValidityProof::new(
            &pubkeys[0],
            &pubkeys[1],
            &pubkeys[2],
            &ciphertext::<3>(&publics, false, 0),
            amounts[0],
            &opening_lo,
            &mut transcript,
        )
        .to_bytes()
        .to_vec(),
        "batched2" => BatchedGroupedCiphertext2HandlesValidityProof::new(
            &pubkeys[0],
            &pubkeys[1],
            &ciphertext::<2>(&publics, true, 0),
            &ciphertext::<2>(&publics, true, 1),
            amounts[0],
            amounts[1],
            &opening_lo,
            &opening_hi,
            &mut transcript,
        )
        .to_bytes()
        .to_vec(),
        "batched3" => BatchedGroupedCiphertext3HandlesValidityProof::new(
            &pubkeys[0],
            &pubkeys[1],
            &pubkeys[2],
            &ciphertext::<3>(&publics, true, 0),
            &ciphertext::<3>(&publics, true, 1),
            amounts[0],
            amounts[1],
            &opening_lo,
            &opening_hi,
            &mut transcript,
        )
        .to_bytes()
        .to_vec(),
        _ => unreachable!("grouped_shape already checked the family"),
    };

    fixture(
        id,
        family,
        &publics,
        &proof,
        0,
        &["sdk-constructor", "success"],
    )
}

/// Edge cases whose prescribed randomness is impractical to obtain from `OsRng`.
pub fn special_fixtures() -> Vec<Fixture> {
    let mut cases = Vec::new();
    for family in ["grouped2", "grouped3", "batched2", "batched3"] {
        cases.push(grouped_fixed_fixture(family, GroupedCase::ZeroAuditor));
        cases.push(grouped_fixed_fixture(family, GroupedCase::ZeroHandles));
        cases.push(grouped_fixed_fixture(family, GroupedCase::ZeroNonce));
    }

    cases.push(percentage_sdk_fixture(
        "percentage-sdk-constructor-equality",
        true,
    ));

    // The real max branch has a zero nonce, while both simulated announcements pass.
    cases.push(percentage_max_fixture(
        "percentage-max-honest-zero-nonce",
        Scalar::from(7u64),
        [
            Scalar::from(17u64) * G + Scalar::from(11u64) * *H,
            Scalar::from(23u64) * G + Scalar::from(13u64) * *H,
        ],
        Scalar::ZERO,
        [Scalar::ONE, Scalar::ONE, Scalar::from(2u64), Scalar::ZERO],
        &["honest-zero-nonce", "percentage-max"],
    ));

    // The real equality branch has Y_delta = 0; Y_max = H and Y_claimed = H.
    cases.push(percentage_equality_fixture(
        "percentage-equality-honest-zero-nonce",
        Scalar::from(17u64) * G + Scalar::from(7u64) * *H,
        Scalar::from(23u64),
        [Scalar::from(11u64), Scalar::from(13u64)],
        [Scalar::ZERO, Scalar::ZERO, Scalar::ONE],
        [Scalar::ONE, Scalar::ZERO],
        &["honest-zero-nonce", "percentage-equality"],
    ));

    // All sampled inputs here are nonzero, but the simulated equality announcement
    // cancels: G + H - C_delta = 0. No generator discrete logarithm is required.
    cases.push(percentage_max_fixture(
        "percentage-max-simulated-equality-cancellation",
        Scalar::from(7u64),
        [G + *H, G + Scalar::from(2u64) * *H],
        Scalar::ONE,
        [Scalar::ONE, Scalar::ONE, Scalar::from(3u64), Scalar::ONE],
        &[
            "nonzero-cancellation",
            "percentage-max",
            "simulated-equality-cancellation",
        ],
    ));

    // The simulated max announcement cancels with z_max = c_max = 1 and
    // C_max = m * G + H; all three real equality nonces remain nonzero.
    cases.push(percentage_equality_fixture(
        "percentage-equality-simulated-max-cancellation",
        Scalar::from(PERCENTAGE_CAP) * G + *H,
        Scalar::from(2u64),
        [Scalar::from(3u64), Scalar::from(5u64)],
        [Scalar::ONE, Scalar::ONE, Scalar::from(2u64)],
        [Scalar::ONE, Scalar::ONE],
        &[
            "nonzero-cancellation",
            "percentage-equality",
            "simulated-max-cancellation",
        ],
    ));
    cases
}

fn grouped_shape(family: &str) -> (usize, bool) {
    match family {
        "grouped2" => (2, false),
        "grouped3" => (3, false),
        "batched2" => (2, true),
        "batched3" => (3, true),
        _ => panic!("unsupported advanced fixture family: {family}"),
    }
}

fn key_points(handles: usize, zero_auditor: bool) -> Vec<RistrettoPoint> {
    (0..handles)
        .map(|index| {
            if zero_auditor && index == handles - 1 {
                RistrettoPoint::identity()
            } else {
                Scalar::from((index + 1) as u64) * *H
            }
        })
        .collect()
}

fn grouped_publics(
    keys: &[RistrettoPoint],
    amounts: [Scalar; 2],
    openings: [Scalar; 2],
    batched: bool,
) -> Vec<RistrettoPoint> {
    let mut publics = keys.to_vec();
    publics.push(amounts[0] * G + openings[0] * *H);
    if batched {
        publics.push(amounts[1] * G + openings[1] * *H);
    }
    for key in keys {
        publics.push(openings[0] * key);
        if batched {
            publics.push(openings[1] * key);
        }
    }
    publics
}

fn pubkey(point: &RistrettoPoint) -> ElGamalPubkey {
    ElGamalPubkey::try_from(point.compress().as_bytes().as_slice()).unwrap()
}

fn ciphertext<const N: usize>(
    publics: &[RistrettoPoint],
    batched: bool,
    component: usize,
) -> GroupedElGamalCiphertext<N> {
    let mut bytes = Vec::with_capacity(32 * (N + 1));
    bytes.extend_from_slice(publics[N + component].compress().as_bytes());
    for index in 0..N {
        let position = if batched {
            N + 2 + 2 * index + component
        } else {
            N + 1 + index
        };
        bytes.extend_from_slice(publics[position].compress().as_bytes());
    }
    GroupedElGamalCiphertext::from_bytes(&bytes).unwrap()
}

#[derive(Clone, Copy)]
enum GroupedCase {
    ZeroAuditor,
    ZeroHandles,
    ZeroNonce,
}

fn grouped_fixed_fixture(family: &str, case: GroupedCase) -> Fixture {
    let (handles, batched) = grouped_shape(family);
    let (suffix, mut tags) = match case {
        GroupedCase::ZeroAuditor => (
            "allowed-zero-auditor",
            vec!["success", "allowed-zero-auditor"],
        ),
        GroupedCase::ZeroHandles => (
            "allowed-zero-handles",
            vec!["success", "allowed-zero-handles"],
        ),
        GroupedCase::ZeroNonce => ("honest-zero-nonce", vec!["honest-zero-nonce"]),
    };
    let id = format!("{family}-{suffix}");
    let keys = key_points(handles, matches!(case, GroupedCase::ZeroAuditor));
    let amounts = [Scalar::from(17u64), Scalar::from(29u64)];
    let openings = if matches!(case, GroupedCase::ZeroHandles) {
        if batched {
            tags.push("combined-identity-handles");
        }
        [Scalar::ZERO; 2]
    } else {
        [Scalar::from(7u64), Scalar::from(11u64)]
    };
    let publics = grouped_publics(&keys, amounts, openings, batched);
    let (y_r, y_x) = if matches!(case, GroupedCase::ZeroNonce) {
        (Scalar::ZERO, Scalar::ONE)
    } else {
        (Scalar::ONE, Scalar::ZERO)
    };

    let mut transcript = context_transcript(family, &id, &publics, 0);
    let (amount, opening) = if batched {
        // The context includes both original ciphertexts. Never override t from Merlin.
        let t = transcript.challenge_scalar(b"t");
        transcript.grouped_ciphertext_validity_proof_domain_separator(handles as u64);
        (amounts[0] + t * amounts[1], openings[0] + t * openings[1])
    } else {
        (amounts[0], openings[0])
    };
    let mut announcements = vec![y_r * *H + y_x * G];
    announcements.extend(keys.iter().map(|key| y_r * key));
    let mut proof = Vec::with_capacity(32 * (handles + 3));
    for (point, label) in announcements.iter().zip(GROUPED_ANNOUNCEMENT_LABELS) {
        let compressed = point.compress();
        transcript.append_point(label, &compressed);
        proof.extend_from_slice(compressed.as_bytes());
    }
    let c = transcript.challenge_scalar(b"c");
    let z_r = c * opening + y_r;
    let z_x = c * amount + y_x;
    proof.extend_from_slice(z_r.as_bytes());
    proof.extend_from_slice(z_x.as_bytes());

    fixture(&id, family, &publics, &proof, 0, &tags)
}

fn percentage_sdk_fixture(id: &str, equality_branch: bool) -> Fixture {
    let percentage_amount = if equality_branch { 17 } else { PERCENTAGE_CAP };
    let delta_amount = 23u64;
    let claimed_amount = if equality_branch { delta_amount } else { 29 };
    let percentage_opening = PedersenOpening::new(Scalar::from(7u64));
    let delta_opening = PedersenOpening::new(Scalar::from(11u64));
    let claimed_opening = PedersenOpening::new(Scalar::from(13u64));
    let percentage_commitment = Pedersen::with(percentage_amount, &percentage_opening);
    let delta_commitment = Pedersen::with(delta_amount, &delta_opening);
    let claimed_commitment = Pedersen::with(claimed_amount, &claimed_opening);
    let publics = [
        *percentage_commitment.get_point(),
        *delta_commitment.get_point(),
        *claimed_commitment.get_point(),
    ];
    let proof = PercentageWithCapProof::new(
        &percentage_commitment,
        &percentage_opening,
        percentage_amount,
        &delta_commitment,
        &delta_opening,
        delta_amount,
        &claimed_commitment,
        &claimed_opening,
        PERCENTAGE_CAP,
        &mut initial_transcript(id),
    );
    let branch = if equality_branch {
        "percentage-equality"
    } else {
        "percentage-max"
    };
    fixture(
        id,
        "percentage",
        &publics,
        &proof.to_bytes(),
        PERCENTAGE_CAP,
        &["sdk-constructor", "success", branch],
    )
}

fn percentage_prover_challenge(
    id: &str,
    publics: &[RistrettoPoint; 3],
    announcements: &[RistrettoPoint; 3],
) -> Scalar {
    let mut transcript = context_transcript("percentage", id, publics, PERCENTAGE_CAP);
    for (point, label) in announcements.iter().zip([
        b"Y_max_proof".as_slice(),
        b"Y_delta".as_slice(),
        b"Y_claimed".as_slice(),
    ]) {
        transcript.append_point(label, &point.compress());
    }
    transcript.challenge_scalar(b"c")
}

fn percentage_bytes(announcements: &[RistrettoPoint; 3], responses: [Scalar; 5]) -> Vec<u8> {
    let [z_max, c_max, z_x, z_delta, z_claimed] = responses;
    let mut proof = Vec::with_capacity(256);
    proof.extend_from_slice(announcements[0].compress().as_bytes());
    proof.extend_from_slice(z_max.as_bytes());
    proof.extend_from_slice(c_max.as_bytes());
    proof.extend_from_slice(announcements[1].compress().as_bytes());
    proof.extend_from_slice(announcements[2].compress().as_bytes());
    proof.extend_from_slice(z_x.as_bytes());
    proof.extend_from_slice(z_delta.as_bytes());
    proof.extend_from_slice(z_claimed.as_bytes());
    proof
}

fn percentage_max_fixture(
    id: &str,
    opening: Scalar,
    equality_publics: [RistrettoPoint; 2],
    nonce: Scalar,
    simulated_equality: [Scalar; 4],
    tags: &[&str],
) -> Fixture {
    let [z_x, z_delta, z_claimed, c_equality] = simulated_equality;
    let publics = [
        Scalar::from(PERCENTAGE_CAP) * G + opening * *H,
        equality_publics[0],
        equality_publics[1],
    ];
    let announcements = [
        nonce * *H,
        z_x * G + z_delta * *H - c_equality * publics[1],
        z_x * G + z_claimed * *H - c_equality * publics[2],
    ];
    let c = percentage_prover_challenge(id, &publics, &announcements);
    let c_max = c - c_equality;
    let z_max = c_max * opening + nonce;
    let proof = percentage_bytes(&announcements, [z_max, c_max, z_x, z_delta, z_claimed]);
    fixture(id, "percentage", &publics, &proof, PERCENTAGE_CAP, tags)
}

fn percentage_equality_fixture(
    id: &str,
    max_commitment: RistrettoPoint,
    amount: Scalar,
    openings: [Scalar; 2],
    nonces: [Scalar; 3],
    simulated_max: [Scalar; 2],
    tags: &[&str],
) -> Fixture {
    let [z_max, c_max] = simulated_max;
    let [y_x, y_delta, y_claimed] = nonces;
    let publics = [
        max_commitment,
        amount * G + openings[0] * *H,
        amount * G + openings[1] * *H,
    ];
    let announcements = [
        z_max * *H - c_max * (max_commitment - Scalar::from(PERCENTAGE_CAP) * G),
        y_x * G + y_delta * *H,
        y_x * G + y_claimed * *H,
    ];
    let c_equality = percentage_prover_challenge(id, &publics, &announcements) - c_max;
    let z_x = c_equality * amount + y_x;
    let z_delta = c_equality * openings[0] + y_delta;
    let z_claimed = c_equality * openings[1] + y_claimed;
    let proof = percentage_bytes(&announcements, [z_max, c_max, z_x, z_delta, z_claimed]);
    fixture(id, "percentage", &publics, &proof, PERCENTAGE_CAP, tags)
}
