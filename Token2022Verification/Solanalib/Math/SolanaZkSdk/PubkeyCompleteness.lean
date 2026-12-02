import Solanalib.Math.SolanaZkSdk.PubkeyDirect

/-!
# Acceptance and rejection of the direct public-key verifier

The source guards are necessary conditions for arbitrary proof data. They are kept separate
from point and scalar representation invariants. In particular, rejection of an identity
announcement does not require a nonidentity public key: an earlier guard may reject first.

The honest-data results use the unguarded prover transcript prefix. That prefix is defined
even when the verifier rejects before drawing a challenge. Its challenge agrees with the
verifier challenge whenever the source guards pass.
-/

namespace Solanalib.Math.SolanaZkSdk.PubkeyValidity

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- **Point C:** the raw identity-key branch preserves the preceding context appends.
No validity condition on the generator, key, announcement or response is needed. -/
theorem verify_direct_pointC_key (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (identity : pubkey.isIdentity = true) :
    proof.verifyDirect transcript H pubkey state =
      (.error ⟨.IdentityPoint⟩,
        PubkeyValidityProof.prepare (PubkeyVerifierBackend.direct transcript H) pubkey state) :=
  PubkeyValidityProof.verify_reject_of_identity
    (PubkeyVerifierBackend.direct transcript H) proof pubkey state identity

/-- **Point C:** an identity announcement rejects for every other raw input.
The public-key guard may already have rejected before announcement validation. -/
theorem verify_direct_pointC_announcement (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (identity : proof.Y = PubkeyValidityProof.compressedIdentity) :
    (proof.verifyDirect transcript H pubkey state).1 ≠ .ok () := by
  cases keyIdentity : pubkey.isIdentity with
  | true =>
    rw [verify_direct_pointC_key transcript H pubkey proof state keyIdentity]
    simp
  | false =>
    change (PubkeyValidityProof.verify (PubkeyVerifierBackend.direct transcript H)
      proof pubkey state).1 ≠ .ok ()
    rw [PubkeyValidityProof.verify_reject_of_compressed_identity
      (PubkeyVerifierBackend.direct transcript H) proof pubkey state keyIdentity identity]
    simp

/-- The announcement guard has this exact error and state when the earlier key guard passes. -/
theorem verify_direct_identity_announcement_state (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (nonidentity : pubkey.isIdentity = false)
    (identity : proof.Y = PubkeyValidityProof.compressedIdentity) :
    proof.verifyDirect transcript H pubkey state =
      (.error ⟨.Transcript .ValidationError⟩,
        PubkeyValidityProof.prepare (PubkeyVerifierBackend.direct transcript H) pubkey state) :=
  PubkeyValidityProof.verify_reject_of_compressed_identity
    (PubkeyVerifierBackend.direct transcript H) proof pubkey state nonidentity identity

/-- Both source guards follow from acceptance; this statement uses no mathematical model. -/
theorem verify_direct_guards_of_ok (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (accepted : (proof.verifyDirect transcript H pubkey state).1 = .ok ()) :
    pubkey.isIdentity = false ∧ proof.Y ≠ PubkeyValidityProof.compressedIdentity := by
  constructor
  · cases keyIdentity : pubkey.isIdentity with
    | false => rfl
    | true =>
      rw [verify_direct_pointC_key transcript H pubkey proof state keyIdentity] at accepted
      contradiction
  · intro identity
    exact verify_direct_pointC_announcement transcript H pubkey proof state identity accepted

/-- **Point B:** the documented equation implies acceptance under the actual source guards.
The remaining conditions interpret raw representations; no challenge or nonce is nonzero. -/
theorem verify_direct_pointB (transcript : PubkeyTranscript)
    (H pubkey Y : RistrettoPoint) (h p y : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (announcementRep : RistrettoRep Y y) (responseValid : proof.z.WF)
    (nonidentity : pubkey.isIdentity = false)
    (nonzeroEncoding : proof.Y ≠ PubkeyValidityProof.compressedIdentity)
    (decoded : RistrettoPoint.decompress proof.Y = some Y)
    (equation : accepts h p y (directChallenge transcript H proof pubkey state)
      (scalarToField proof.z)) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () :=
  (verify_direct_ok_iff_equation transcript H pubkey Y h p y proof state generatorRep
    pubkeyRep announcementRep responseValid nonidentity nonzeroEncoding decoded).mpr equation

/-- The full A/B classification exposes guards and actual successful decoding on acceptance.
Announcement decoding and validity are conclusions in the forward direction. -/
theorem verify_direct_ok_iff_conditions (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔
      pubkey.isIdentity = false ∧
      proof.Y ≠ PubkeyValidityProof.compressedIdentity ∧
      ∃ (Y : RistrettoPoint) (y : Edwards.RistrettoGroup),
        RistrettoPoint.decompress proof.Y = some Y ∧ RistrettoRep Y y ∧
        accepts h p y (directChallenge transcript H proof pubkey state)
          (scalarToField proof.z) := by
  constructor
  · intro accepted
    obtain ⟨keyGuard, announcementGuard⟩ :=
      verify_direct_guards_of_ok transcript H pubkey proof state accepted
    exact ⟨keyGuard, announcementGuard,
      verify_direct_pointA transcript H pubkey h p proof state generatorRep pubkeyRep
        responseValid accepted⟩
  · rintro ⟨keyGuard, announcementGuard, Y, y, decoded, announcementRep, equation⟩
    exact verify_direct_pointB transcript H pubkey Y h p y proof state generatorRep
      pubkeyRep announcementRep responseValid keyGuard announcementGuard decoded equation

end Solanalib.Math.SolanaZkSdk.PubkeyValidity
