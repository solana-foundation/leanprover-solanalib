//! SDK constructor baselines and prescribed-randomness fixtures for the four basic proofs.
//!
//! Constructor calls use the unchanged pinned SDK sigma source. The special fixtures encode
//! the source honest formulas with specified random scalars, and obtain their challenge from
//! the unconditional prover transcript, even when the verifier rejects an identity earlier.
//! Point-equation assertions below check fixture integrity; the SDK verifier remains the oracle.

use crate::{
    fixture::{context_transcript, fixture, initial_transcript, Fixture},
    sigma_proofs::{
        ciphertext_ciphertext_equality::CiphertextCiphertextEqualityProof,
        ciphertext_commitment_equality::CiphertextCommitmentEqualityProof,
        pubkey_validity::PubkeyValidityProof, zero_ciphertext::ZeroCiphertextProof,
    },
};
use curve25519_dalek::{ristretto::RistrettoPoint, scalar::Scalar, traits::IsIdentity};
use solana_zk_sdk::{
    encryption::{
        elgamal::ElGamalKeypair,
        pedersen::{Pedersen, PedersenOpening, G, H},
    },
    transcript::TranscriptProtocol,
};

const EQUALITY_ANNOUNCEMENT_LABELS: [&[u8]; 4] = [b"Y_0", b"Y_1", b"Y_2", b"Y_3"];
const EQUALITY_RESPONSE_LABELS: [&[u8]; 3] = [b"z_s", b"z_x", b"z_r"];

/// Generate a proof through the actual SDK constructor under the transcript for this case.
pub fn sdk_fixture(family: &str, id: &str) -> Fixture {
    let keypair = ElGamalKeypair::new(Scalar::from(5_u64).into());
    let opening = PedersenOpening::new(Scalar::from(7_u64));
    let second_opening = PedersenOpening::new(Scalar::from(11_u64));
    let mut transcript = initial_transcript(id);

    let (publics, proof) = match family {
        "pubkey" => (
            vec![*keypair.pubkey().get_point()],
            PubkeyValidityProof::new(&keypair, &mut transcript)
                .to_bytes()
                .to_vec(),
        ),
        "zero" => {
            let ciphertext = keypair.pubkey().encrypt_with_u64(0, &opening);
            let publics = vec![
                *keypair.pubkey().get_point(),
                *ciphertext.commitment.get_point(),
                *ciphertext.handle.get_point(),
            ];
            let proof = ZeroCiphertextProof::new(&keypair, &ciphertext, &mut transcript);
            (publics, proof.to_bytes().to_vec())
        }
        "ct-commitment" => {
            let amount = 17_u64;
            let ciphertext = keypair.pubkey().encrypt_with_u64(amount, &opening);
            let commitment = Pedersen::with(amount, &second_opening);
            let publics = vec![
                *keypair.pubkey().get_point(),
                *ciphertext.commitment.get_point(),
                *ciphertext.handle.get_point(),
                *commitment.get_point(),
            ];
            let proof = CiphertextCommitmentEqualityProof::new(
                &keypair,
                &ciphertext,
                &commitment,
                &second_opening,
                amount,
                &mut transcript,
            );
            (publics, proof.to_bytes().to_vec())
        }
        "ct-ciphertext" => {
            let amount = 17_u64;
            let second_keypair = ElGamalKeypair::new(Scalar::from(13_u64).into());
            let first = keypair.pubkey().encrypt_with_u64(amount, &opening);
            let second = second_keypair
                .pubkey()
                .encrypt_with_u64(amount, &second_opening);
            let publics = vec![
                *keypair.pubkey().get_point(),
                *second_keypair.pubkey().get_point(),
                *first.commitment.get_point(),
                *first.handle.get_point(),
                *second.commitment.get_point(),
                *second.handle.get_point(),
            ];
            let proof = CiphertextCiphertextEqualityProof::new(
                &keypair,
                second_keypair.pubkey(),
                &first,
                &second,
                &second_opening,
                amount,
                &mut transcript,
            );
            (publics, proof.to_bytes().to_vec())
        }
        family => panic!("unsupported basic fixture family {family}"),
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

/// Honest excluded cases and accepted zero-value cases relevant to the hypothesis audit.
pub fn special_fixtures() -> Vec<Fixture> {
    let mut cases = vec![
        pubkey_fixed_fixture("pubkey-honest-zero-nonce", Scalar::ZERO),
        zero_fixed_fixture(
            "zero-honest-zero-nonce",
            Scalar::ONE,
            Scalar::ZERO,
            &["honest-zero-nonce"],
        ),
        zero_fixed_fixture(
            "zero-honest-zero-opening",
            Scalar::ZERO,
            Scalar::ONE,
            &["honest-zero-opening"],
        ),
    ];

    for family in ["ct-commitment", "ct-ciphertext"] {
        cases.push(equality_fixed_fixture(
            family,
            &format!("{family}-honest-zero-nonce"),
            Scalar::ZERO,
            Scalar::ONE,
            *H,
            [Scalar::ZERO, Scalar::ONE, Scalar::ONE],
            &["honest-zero-nonce"],
        ));

        // D = G makes Y_1 = (-1) * G + 1 * D = 0, while every sampled nonce is nonzero.
        // The public ciphertext is C = 2 * G, D = G, with decryption secret s = 1.
        cases.push(equality_fixed_fixture(
            family,
            &format!("{family}-nonzero-nonce-y1-cancellation"),
            Scalar::ONE,
            Scalar::ONE,
            G,
            [Scalar::ONE, -Scalar::ONE, Scalar::ONE],
            &["source-cancellation", "nonzero-cancellation"],
        ));
    }

    cases.push(equality_fixed_fixture(
        "ct-ciphertext",
        "ct-ciphertext-honest-zero-opening-nonce",
        Scalar::ZERO,
        Scalar::ONE,
        *H,
        [Scalar::ONE, Scalar::ONE, Scalar::ZERO],
        &["honest-zero-nonce", "zero-opening-nonce"],
    ));

    // x = r = 0 makes the second ciphertext identically zero. With nonces (1, 0, 1),
    // all four announcements equal H and the unchanged verifier accepts.
    cases.push(equality_fixed_fixture(
        "ct-ciphertext",
        "ct-ciphertext-allowed-zero-second-ciphertext",
        Scalar::ZERO,
        Scalar::ZERO,
        *H,
        [Scalar::ONE, Scalar::ZERO, Scalar::ONE],
        &[
            "success",
            "allowed-zero-second-ciphertext",
            "allowed-zero-opening",
        ],
    ));

    // x = 1, r = y_r = 0, D = G gives public commitments 2G and G and announcements H, 2G, G.
    // Neither the opening nor its masking nonce needs to be nonzero in this family.
    cases.push(equality_fixed_fixture(
        "ct-commitment",
        "ct-commitment-allowed-zero-opening-and-nonce",
        Scalar::ONE,
        Scalar::ZERO,
        G,
        [Scalar::ONE, Scalar::ONE, Scalar::ZERO],
        &["success", "allowed-zero-opening", "allowed-zero-y-r"],
    ));
    cases
}

fn proof_bytes(announcements: &[RistrettoPoint], responses: &[Scalar]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(32 * (announcements.len() + responses.len()));
    for announcement in announcements {
        bytes.extend_from_slice(announcement.compress().as_bytes());
    }
    for response in responses {
        bytes.extend_from_slice(response.as_bytes());
    }
    bytes
}

fn pubkey_fixed_fixture(id: &str, nonce: Scalar) -> Fixture {
    let public = *H; // source keypair with secret s = 1, so P = s^(-1) H = H.
    let announcement = nonce * *H;
    let mut transcript = context_transcript("pubkey", id, &[public], 0);
    transcript.append_point(b"Y", &announcement.compress());
    let challenge = transcript.challenge_scalar(b"c");
    let response = challenge + nonce;
    assert_eq!(response * *H - challenge * public, announcement);
    let proof = proof_bytes(&[announcement], &[response]);
    fixture(id, "pubkey", &[public], &proof, 0, &["honest-zero-nonce"])
}

fn zero_fixed_fixture(id: &str, opening: Scalar, nonce: Scalar, tags: &[&str]) -> Fixture {
    let public = *H; // source secret s = 1.
    let commitment = opening * *H;
    let handle = opening * public;
    let publics = [public, commitment, handle];
    let announcements = [nonce * public, nonce * handle];
    let mut transcript = context_transcript("zero", id, &publics, 0);
    transcript.append_point(b"Y_P", &announcements[0].compress());
    transcript.append_point(b"Y_D", &announcements[1].compress());
    let challenge = transcript.challenge_scalar(b"c");
    let response = challenge + nonce;
    transcript.append_scalar(b"z", &response);
    let _weight = transcript.challenge_scalar(b"w");
    assert_eq!(response * public - challenge * *H, announcements[0]);
    assert_eq!(response * handle - challenge * commitment, announcements[1]);
    let proof = proof_bytes(&announcements, &[response]);
    fixture(id, "zero", &publics, &proof, 0, tags)
}

#[allow(clippy::too_many_arguments)]
fn equality_fixed_fixture(
    family: &str,
    id: &str,
    amount: Scalar,
    opening: Scalar,
    first_handle: RistrettoPoint,
    nonces: [Scalar; 3],
    tags: &[&str],
) -> Fixture {
    let first_pubkey = *H; // a consistent source keypair with secret s = 1.
    let second_pubkey = *H;
    let first_commitment = amount * G + first_handle;
    let second_commitment = amount * G + opening * *H;
    let second_handle = opening * second_pubkey;
    let ciphertext_pair = match family {
        "ct-commitment" => false,
        "ct-ciphertext" => true,
        _ => panic!("unsupported equality fixture family {family}"),
    };
    let publics = if ciphertext_pair {
        vec![
            first_pubkey,
            second_pubkey,
            first_commitment,
            first_handle,
            second_commitment,
            second_handle,
        ]
    } else {
        vec![
            first_pubkey,
            first_commitment,
            first_handle,
            second_commitment,
        ]
    };
    let [y_s, y_x, y_r] = nonces;
    let mut announcements = vec![
        y_s * first_pubkey,
        y_x * G + y_s * first_handle,
        y_x * G + y_r * *H,
    ];
    if ciphertext_pair {
        announcements.push(y_r * second_pubkey);
    }
    if tags.contains(&"source-cancellation") {
        assert!(nonces.iter().all(|nonce| *nonce != Scalar::ZERO));
        assert!(announcements[1].is_identity());
    }

    let mut transcript = context_transcript(family, id, &publics, 0);
    for (announcement, label) in announcements.iter().zip(EQUALITY_ANNOUNCEMENT_LABELS) {
        // The constructor appends every point, including the identity; validation is verifier-only.
        transcript.append_point(label, &announcement.compress());
    }
    let challenge = transcript.challenge_scalar(b"c");
    let responses = [
        challenge + y_s,
        challenge * amount + y_x,
        challenge * opening + y_r,
    ];
    for (response, label) in responses.iter().zip(EQUALITY_RESPONSE_LABELS) {
        transcript.append_scalar(label, response);
    }
    let _weight = transcript.challenge_scalar(b"w");

    // Check each honest equation separately, without relying on cancellation in a folded MSM.
    assert_eq!(
        responses[0] * first_pubkey - challenge * *H,
        announcements[0]
    );
    assert_eq!(
        responses[1] * G + responses[0] * first_handle - challenge * first_commitment,
        announcements[1]
    );
    assert_eq!(
        responses[1] * G + responses[2] * *H - challenge * second_commitment,
        announcements[2]
    );
    if ciphertext_pair {
        assert_eq!(
            responses[2] * second_pubkey - challenge * second_handle,
            announcements[3]
        );
    }

    let proof = proof_bytes(&announcements, &responses);
    fixture(id, family, &publics, &proof, 0, tags)
}
