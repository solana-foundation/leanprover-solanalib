import Solanalib.Math.SolanaZkSdk.ZeroCiphertextHonest

/-!
# Direct zero-ciphertext constructor

These proofs follow the nonce-taking functionalization of the source constructor. The
announcements use the actual Dalek variable-base multiplication and compression. The response
uses the actual direct scalar operations and the primary challenge computed from those
announcements. The source constructor permits a zero nonce, so this file proves that the
resulting proof is rejected without assuming a witness or nonzero public data.
-/

namespace Solanalib.Math.SolanaZkSdk.ZeroCiphertext

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- The source constructor encodes the nonce multiple of the public key, including zero. -/
theorem create_with_nonce_YP_encoded (transcript : SigmaTranscript)
    (P C D : RistrettoPoint) (secret nonce : Scalar.Value) (state : transcript.State)
    {p : Edwards.RistrettoGroup} (hP : RistrettoRep P p) (hnonce : nonce.WF) :
    EncodedPoint (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.Y_P
      (scalarToField nonce • p) := by
  exact encoded_point_compress (ristretto_scalar_mul_rep nonce hP hnonce)

/-- The source constructor encodes the nonce multiple of the ciphertext handle, including zero. -/
theorem create_with_nonce_YD_encoded (transcript : SigmaTranscript)
    (P C D : RistrettoPoint) (secret nonce : Scalar.Value) (state : transcript.State)
    {d : Edwards.RistrettoGroup} (hD : RistrettoRep D d) (hnonce : nonce.WF) :
    EncodedPoint (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.Y_D
      (scalarToField nonce • d) := by
  exact encoded_point_compress (ristretto_scalar_mul_rep nonce hD hnonce)

/-- The actual response is canonical. Multiplication canonicalizes the secret product,
so no canonicality premise on the stored secret is required. -/
theorem create_with_nonce_response_wf (transcript : SigmaTranscript)
    (P C D : RistrettoPoint) (secret nonce : Scalar.Value) (state : transcript.State)
    (hnonce : nonce.WF) :
    (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.z.WF := by
  change (Scalar.add (Scalar.mul _ secret) nonce).WF
  exact scalar_add_wf _ nonce (scalar_mul_wf _ secret) hnonce

/-- The direct response has the honest field value at the constructor challenge prefix.
The primary challenge prefix depends only on the announcements and precedes the response. -/
theorem create_with_nonce_response_value (transcript : SigmaTranscript)
    (P C D : RistrettoPoint) (secret nonce : Scalar.Value) (state : transcript.State)
    (hnonce : nonce.WF) :
    scalarToField (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.z =
      directChallenge transcript
        (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1 P C D state *
        scalarToField secret + scalarToField nonce := by
  change scalarToField (Scalar.add (Scalar.mul _ secret) nonce) = _
  rw [scalar_add_value _ nonce (scalar_mul_wf _ secret) hnonce, scalar_mul_value]
  rfl

/-- **D, source constructor:** acceptance has an exact criterion for every canonical nonce.
Representation and the witness supply the honest data; neither contains a nonce guard. -/
theorem verify_create_with_nonce_iff (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (h p ct d : Edwards.RistrettoGroup)
    (secret nonce : Scalar.Value) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hnonce : nonce.WF) (generatorNonzero : h ≠ 0)
    (witness : Witness h p ct d (scalarToField secret)) :
    ((ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.verifyDirect
      transcript H P C D state).1 = .ok () ↔ ct ≠ 0 ∧ scalarToField nonce ≠ 0 := by
  exact verify_direct_honest_iff transcript
    (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1 H P C D
    h p ct d state hH hP hC hD
    (create_with_nonce_response_wf transcript P C D secret nonce state hnonce)
    (scalarToField secret) (scalarToField nonce) generatorNonzero witness
    (create_with_nonce_YP_encoded transcript P C D secret nonce state hP hnonce)
    (create_with_nonce_YD_encoded transcript P C D secret nonce state hD hnonce)
    (create_with_nonce_response_value transcript P C D secret nonce state hnonce)

/-- For a commitment with the zero-value opening formula, the source constructor is accepted
exactly when the opening and nonce are nonzero. Both zero cases remain in the theorem domain. -/
theorem verify_create_with_nonce_opening_iff (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (h p ct d : Edwards.RistrettoGroup)
    (secret nonce : Scalar.Value) (opening : ZMod L) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hnonce : nonce.WF) (generatorNonzero : h ≠ 0)
    (witness : Witness h p ct d (scalarToField secret)) (commitment : ct = opening • h) :
    ((ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.verifyDirect
      transcript H P C D state).1 = .ok () ↔ opening ≠ 0 ∧ scalarToField nonce ≠ 0 := by
  rw [verify_create_with_nonce_iff transcript H P C D h p ct d secret nonce state
    hH hP hC hD hnonce generatorNonzero witness, commitment]
  constructor
  · rintro ⟨hrH, hy⟩
    exact ⟨(smul_ne_zero_iff.mp hrH).1, hy⟩
  · rintro ⟨hr, hy⟩
    exact ⟨smul_ne_zero_iff.mpr ⟨hr, generatorNonzero⟩, hy⟩

/-- A canonical nonce with zero field value produces an identity announcement and is rejected.
The remaining points, secret, transcript, and witness relation are unrestricted. -/
theorem verify_create_with_zero_value_nonce_not_ok (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (secret nonce : Scalar.Value) (state : transcript.State)
    {p : Edwards.RistrettoGroup} (hP : RistrettoRep P p) (hnonce : nonce.WF)
    (hzero : scalarToField nonce = 0) :
    ((ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.verifyDirect
      transcript H P C D state).1 ≠ .ok () := by
  have encoded := create_with_nonce_YP_encoded transcript P C D secret nonce state hP hnonce
  rw [hzero, zero_smul] at encoded
  exact ZeroCiphertextProof.verify_not_ok_of_announcement_identity transcript H
    (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1 P C D state
    ((sigma_is_identity_encoding_of_encoded encoded).mpr rfl)

/-- The literal zero nonce is admitted by the source constructor and rejected by its verifier. -/
theorem verify_create_with_nonce_zero_not_ok (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (secret : Scalar.Value) (state : transcript.State)
    {p : Edwards.RistrettoGroup} (hP : RistrettoRep P p) :
    ((ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1.verifyDirect
      transcript H P C D state).1 ≠ .ok () :=
  verify_create_with_zero_value_nonce_not_ok transcript H P C D secret Scalar.ZERO state hP
    scalar_zero_wf scalar_zero_value

/-- A zero opening gives an identity commitment in the zero-value commitment formula.
Given its explicit point representation, the constructed proof is rejected before context
hashing, regardless of the nonce, secret, or remaining public points. -/
theorem verify_create_with_zero_opening_rejects (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (secret nonce : Scalar.Value) (state : transcript.State)
    (zeroOpening : RistrettoRep C 0) :
    (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.verifyDirect
      transcript H P C D state = (.error ⟨.IdentityPoint⟩, state) :=
  verify_direct_zero_commitment_rejects transcript
    (ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1 H P C D state
    zeroOpening

/-- With a zero nonce and nonzero constructor challenge, the response reveals the secret field
value by division. This fact does not require verifier acceptance or a witness relation. -/
theorem create_with_nonce_zero_recovers_secret (transcript : SigmaTranscript)
    (P C D : RistrettoPoint) (secret : Scalar.Value) (state : transcript.State)
    (challengeNonzero : directChallenge transcript
      (ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1
      P C D state ≠ 0) :
    scalarToField
      (ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1.z /
      directChallenge transcript
        (ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1
        P C D state =
      scalarToField secret := by
  rw [create_with_nonce_response_value transcript P C D secret Scalar.ZERO state scalar_zero_wf,
    scalar_zero_value, add_zero]
  exact mul_div_cancel_left₀ _ challengeNonzero

end Solanalib.Math.SolanaZkSdk.ZeroCiphertext
