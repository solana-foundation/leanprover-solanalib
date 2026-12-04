//! Prepare native challenge bytes for the direct Lean verifier replay.
//!
//! The append order and the paths reaching each challenge follow `sigma_proofs/*.rs` and
//! `transcript.rs` from SDK 8.0.1, revision 509d67bb656a61f1be121a66afebb4338401ffb0.
//! This is only transcript-prefix preparation: the unmodified SDK verifier supplies the
//! reference result, and its final transcript probe is independently compared with the
//! replay of events from Lean. No algebraic acceptance calculation occurs in this module.

use curve25519_dalek::{ristretto::CompressedRistretto, traits::IsIdentity};
use merlin::Transcript;

struct Recorder {
    transcript: Transcript,
    tape: Vec<String>,
}

impl Recorder {
    fn new(id: &str) -> Self {
        Self {
            transcript: crate::initial_transcript(id),
            tape: Vec::new(),
        }
    }

    fn append(&mut self, label: &'static [u8], data: &[u8]) {
        self.transcript.append_message(label, data);
    }

    fn append_u64(&mut self, label: &'static [u8], value: u64) {
        self.transcript.append_u64(label, value);
    }

    fn domain(&mut self, domain: &[u8]) {
        self.append(b"dom-sep", domain);
    }

    fn validate_and_append(&mut self, label: &'static [u8], point: &[u8; 32]) -> bool {
        if CompressedRistretto(*point).is_identity() {
            false
        } else {
            self.append(label, point);
            true
        }
    }

    fn challenge(&mut self, label: &'static [u8]) {
        let mut bytes = [0_u8; 64];
        self.transcript.challenge_bytes(label, &mut bytes);
        self.tape.push(hex::encode(bytes));
    }
}

fn concatenated(points: &[[u8; 32]], indices: &[usize]) -> Vec<u8> {
    indices.iter().flat_map(|&i| points[i]).collect()
}

const ANNOUNCEMENT_LABELS: [&[u8]; 4] = [b"Y_0", b"Y_1", b"Y_2", b"Y_3"];

/// The shared direct grouped verifier starts at its domain separator, without context hashing.
fn grouped_prefix(recorder: &mut Recorder, proof: &[[u8; 32]], handles: usize) {
    recorder.domain(b"validity-proof");
    recorder.append_u64(b"handles", handles as u64);
    for i in 0..handles {
        if !recorder.validate_and_append(ANNOUNCEMENT_LABELS[i], &proof[i]) {
            return;
        }
    }
    // The final announcement belongs to the optional auditor key and is not identity-guarded.
    recorder.append(ANNOUNCEMENT_LABELS[handles], &proof[handles]);
    recorder.challenge(b"c");
    recorder.append(b"z_r", &proof[handles + 1]);
    recorder.append(b"z_x", &proof[handles + 2]);
    recorder.challenge(b"w");
}

/// Produce only the 64-byte Merlin squeezes actually reached by the pinned source verifier.
pub fn verifier_tape(fixture: &crate::Fixture) -> Vec<String> {
    if crate::parse_proof(fixture).is_err() {
        return Vec::new();
    }
    let points: Vec<_> = fixture.publics.iter().map(|s| crate::point(s)).collect();
    let publics: Vec<[u8; 32]> = points.iter().map(|p| p.compress().to_bytes()).collect();
    let proof = crate::chunks(&fixture.proof);
    let mut recorder = Recorder::new(&fixture.id);
    let any_identity = |indices: &[usize]| indices.iter().any(|&i| points[i].is_identity());

    match fixture.family.as_str() {
        "pubkey" => {
            recorder.append(b"pubkey", &publics[0]);
            recorder.domain(b"pubkey-proof");
            // This public guard follows context hashing only in the public-key verifier.
            if any_identity(&[0]) || !recorder.validate_and_append(b"Y", &proof[0]) {
                return recorder.tape;
            }
            recorder.challenge(b"c");
        }
        "zero" => {
            if any_identity(&[0, 1, 2]) {
                return recorder.tape;
            }
            recorder.append(b"pubkey", &publics[0]);
            recorder.append(b"ciphertext", &concatenated(&publics, &[1, 2]));
            recorder.domain(b"zero-ciphertext-proof");
            if !recorder.validate_and_append(b"Y_P", &proof[0]) {
                return recorder.tape;
            }
            recorder.append(b"Y_D", &proof[1]);
            recorder.challenge(b"c");
            recorder.append(b"z", &proof[2]);
            recorder.challenge(b"w");
        }
        "ct-commitment" => {
            if any_identity(&[0, 1, 2, 3]) {
                return recorder.tape;
            }
            recorder.append(b"pubkey", &publics[0]);
            recorder.append(b"ciphertext", &concatenated(&publics, &[1, 2]));
            recorder.append(b"commitment", &publics[3]);
            recorder.domain(b"ciphertext-commitment-equality-proof");
            for i in 0..3 {
                if !recorder.validate_and_append(ANNOUNCEMENT_LABELS[i], &proof[i]) {
                    return recorder.tape;
                }
            }
            recorder.challenge(b"c");
            recorder.append(b"z_s", &proof[3]);
            recorder.append(b"z_x", &proof[4]);
            recorder.append(b"z_r", &proof[5]);
            recorder.challenge(b"w");
        }
        "ct-ciphertext" => {
            // Both fields of the second ciphertext are deliberately unguarded.
            if any_identity(&[0, 1, 2, 3]) {
                return recorder.tape;
            }
            recorder.append(b"first-pubkey", &publics[0]);
            recorder.append(b"second-pubkey", &publics[1]);
            recorder.append(b"first-ciphertext", &concatenated(&publics, &[2, 3]));
            recorder.append(b"second-ciphertext", &concatenated(&publics, &[4, 5]));
            recorder.domain(b"ciphertext-ciphertext-equality-proof");
            for i in 0..4 {
                if !recorder.validate_and_append(ANNOUNCEMENT_LABELS[i], &proof[i]) {
                    return recorder.tape;
                }
            }
            recorder.challenge(b"c");
            recorder.append(b"z_s", &proof[4]);
            recorder.append(b"z_x", &proof[5]);
            recorder.append(b"z_r", &proof[6]);
            recorder.challenge(b"w");
        }
        "grouped2" => {
            if any_identity(&[0, 2]) {
                return recorder.tape;
            }
            recorder.append(b"first-pubkey", &publics[0]);
            recorder.append(b"second-pubkey", &publics[1]);
            recorder.append(b"grouped-ciphertext", &concatenated(&publics, &[2, 3, 4]));
            grouped_prefix(&mut recorder, &proof, 2);
        }
        "grouped3" => {
            if any_identity(&[0, 1, 3]) {
                return recorder.tape;
            }
            recorder.append(b"first-pubkey", &publics[0]);
            recorder.append(b"second-pubkey", &publics[1]);
            recorder.append(b"third-pubkey", &publics[2]);
            recorder.append(
                b"grouped-ciphertext",
                &concatenated(&publics, &[3, 4, 5, 6]),
            );
            grouped_prefix(&mut recorder, &proof, 3);
        }
        "batched2" => {
            if any_identity(&[0, 2, 3]) {
                return recorder.tape;
            }
            recorder.append(b"first-pubkey", &publics[0]);
            recorder.append(b"second-pubkey", &publics[1]);
            recorder.append(
                b"grouped-ciphertext-lo",
                &concatenated(&publics, &[2, 4, 6]),
            );
            recorder.append(
                b"grouped-ciphertext-hi",
                &concatenated(&publics, &[3, 5, 7]),
            );
            recorder.domain(b"batched-validity-proof");
            recorder.append_u64(b"handles", 2);
            recorder.challenge(b"t");
            // Combining points does not modify the transcript, and verify_direct hashes no
            // combined context or combined-commitment guard before the next domain separator.
            grouped_prefix(&mut recorder, &proof, 2);
        }
        "batched3" => {
            if any_identity(&[0, 1, 3, 4]) {
                return recorder.tape;
            }
            recorder.append(b"first-pubkey", &publics[0]);
            recorder.append(b"second-pubkey", &publics[1]);
            recorder.append(b"third-pubkey", &publics[2]);
            recorder.append(
                b"grouped-ciphertext-lo",
                &concatenated(&publics, &[3, 5, 7, 9]),
            );
            recorder.append(
                b"grouped-ciphertext-hi",
                &concatenated(&publics, &[4, 6, 8, 10]),
            );
            recorder.domain(b"batched-validity-proof");
            recorder.append_u64(b"handles", 3);
            recorder.challenge(b"t");
            grouped_prefix(&mut recorder, &proof, 3);
        }
        "percentage" => {
            if any_identity(&[0, 1, 2]) {
                return recorder.tape;
            }
            recorder.append(b"percentage-commitment", &publics[0]);
            recorder.append(b"delta-commitment", &publics[1]);
            recorder.append(b"claimed-commitment", &publics[2]);
            recorder.append_u64(b"max-value", fixture.cap.parse().expect("u64 cap"));
            recorder.domain(b"percentage-with-cap-proof");
            if !recorder.validate_and_append(b"Y_max_proof", &proof[0])
                || !recorder.validate_and_append(b"Y_delta", &proof[3])
                || !recorder.validate_and_append(b"Y_claimed", &proof[4])
            {
                return recorder.tape;
            }
            // Unlike every other base family, this verifier decompresses announcements
            // before reaching its first squeeze. All three validations precede any decode.
            if [0, 3, 4]
                .iter()
                .any(|&i| CompressedRistretto(proof[i]).decompress().is_none())
            {
                return recorder.tape;
            }
            recorder.challenge(b"c");
            recorder.append(b"z_max", &proof[1]);
            recorder.append(b"c_max_proof", &proof[2]);
            recorder.append(b"z_x", &proof[5]);
            recorder.append(b"z_delta_real", &proof[6]);
            recorder.append(b"z_claimed", &proof[7]);
            recorder.challenge(b"w");
        }
        family => panic!("unknown verifier family {family}"),
    }
    recorder.tape
}
