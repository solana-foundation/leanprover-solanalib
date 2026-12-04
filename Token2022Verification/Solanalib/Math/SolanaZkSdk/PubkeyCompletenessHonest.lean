import Solanalib.Math.SolanaZkSdk.PubkeyCompleteness
import Solanalib.Math.Curve25519Dalek.RistrettoOperations
import Solanalib.Math.Curve25519Dalek.RistrettoRepFacts
import Solanalib.Math.Curve25519Dalek.ScalarWide

/-!
# Honest public-key proofs and the completeness gap

Honesty specifies only the witness equation, actual point compression and scalar response
formula. It does not impose source guards or restrict the nonce. Zero nonces are therefore
included. The source verifier rejects those honest proofs before drawing its challenge.

`directChallenge` is a total definition of the context/announcement/challenge prefix used
by the honest prover. On early rejection it does not describe a challenge drawn by the
verifier. The counterexample below uses this prefix and the direct Dalek operations for
the announcement and response. It does not change the assessed Rust verifier.
-/

namespace Solanalib.Math.SolanaZkSdk.PubkeyValidity

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- The honest transcript prefix depends on the announcement, not the response computed
after squeezing its challenge. This also makes the honest response equation well-defined. -/
theorem directChallenge_eq_of_same_announcement (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (left right : PubkeyValidityProof)
    (state : transcript.State) (sameAnnouncement : left.Y = right.Y) :
    directChallenge transcript H left pubkey state =
      directChallenge transcript H right pubkey state := by
  simp only [directChallenge, observedChallenge, PubkeyValidityProof.challenge,
    sameAnnouncement]

/-- Valid source encodings discharge decoding and translate each source guard exactly.
The equation is the sole remaining algebraic condition; identity points are not excluded
by the encoding relation itself. -/
theorem verify_direct_encoded_iff (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p y : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (announcement : EncodedPoint proof.Y y) (responseValid : proof.z.WF) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔
      p ≠ 0 ∧ y ≠ 0 ∧
      accepts h p y (directChallenge transcript H proof pubkey state) (scalarToField proof.z) := by
  obtain ⟨Y, decoded, announcementRep⟩ := encoded_point_decode announcement
  have keyGuard : pubkey.isIdentity = false ↔ p ≠ 0 := by
    simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff pubkeyRep]
  have announcementGuard : proof.Y ≠ PubkeyValidityProof.compressedIdentity ↔ y ≠ 0 :=
    not_congr (encoded_point_identity_iff announcement)
  constructor
  · intro accepted
    obtain ⟨keyNonidentity, encodingNonidentity⟩ :=
      verify_direct_guards_of_ok transcript H pubkey proof state accepted
    refine ⟨keyGuard.mp keyNonidentity, announcementGuard.mp encodingNonidentity, ?_⟩
    exact (verify_direct_ok_iff_equation transcript H pubkey Y h p y proof state
      generatorRep pubkeyRep announcementRep responseValid keyNonidentity
      encodingNonidentity decoded).mp accepted
  · rintro ⟨keyNonzero, announcementNonzero, equation⟩
    exact verify_direct_pointB transcript H pubkey Y h p y proof state generatorRep pubkeyRep
      announcementRep responseValid (keyGuard.mpr keyNonzero)
      (announcementGuard.mpr announcementNonzero) decoded equation

/-- **Point D:** for unrestricted honest formulas, acceptance is equivalent to the two
semantic source guards. Algebraic completeness supplies the equation for every nonce,
including zero; no source guard is a hypothesis of honesty. -/
theorem honest_accepts_iff_points (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State) (witness nonce : ZMod L)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF) (keyRelation : R h p witness)
    (announcement : EncodedPoint proof.Y (nonce • h))
    (response : scalarToField proof.z =
      directChallenge transcript H proof pubkey state * witness + nonce) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔
      p ≠ 0 ∧ nonce • h ≠ 0 := by
  rw [verify_direct_encoded_iff transcript H pubkey h p (nonce • h) proof state
    generatorRep pubkeyRep announcement responseValid]
  have equation : accepts h p (nonce • h) (directChallenge transcript H proof pubkey state)
      (scalarToField proof.z) := by
    rw [response]
    exact completeness h p witness keyRelation _ nonce
  simp only [equation, and_true]

/-- With a nonzero generator, the exact excluded honest cases are the zero witness and
zero nonce. The algebraic witness alone does not justify either nonzero condition. -/
theorem honest_accepts_iff (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State) (witness nonce : ZMod L)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF) (keyRelation : R h p witness)
    (announcement : EncodedPoint proof.Y (nonce • h))
    (response : scalarToField proof.z =
      directChallenge transcript H proof pubkey state * witness + nonce)
    (nonzeroGenerator : h ≠ 0) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔
      witness ≠ 0 ∧ nonce ≠ 0 := by
  rw [honest_accepts_iff_points transcript H pubkey h p proof state witness nonce
    generatorRep pubkeyRep responseValid keyRelation announcement response]
  change p = witness • h at keyRelation
  rw [keyRelation]
  simp only [ne_eq, smul_eq_zero, nonzeroGenerator, or_false]

/-- The Rust constructor asserts a nonzero secret. A consistent keypair therefore derives
the public-key guard, leaving exactly the zero-nonce completeness gap. -/
theorem honest_keypair_accepts_iff (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State) (secret nonce : ZMod L)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF) (keyRelation : R h p secret⁻¹)
    (announcement : EncodedPoint proof.Y (nonce • h))
    (response : scalarToField proof.z =
      directChallenge transcript H proof pubkey state * secret⁻¹ + nonce)
    (nonzeroGenerator : h ≠ 0) (nonzeroSecret : secret ≠ 0) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔ nonce ≠ 0 := by
  rw [honest_accepts_iff transcript H pubkey h p proof state secret⁻¹ nonce generatorRep
    pubkeyRep responseValid keyRelation announcement response nonzeroGenerator]
  constructor
  · exact And.right
  · intro nonzeroNonce
    exact ⟨inv_ne_zero nonzeroSecret, nonzeroNonce⟩

/-- An honestly compressed identity rejects regardless of the other raw inputs. -/
theorem verify_direct_encoded_zero_rejected (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (announcement : EncodedPoint proof.Y 0) :
    (proof.verifyDirect transcript H pubkey state).1 ≠ .ok () := by
  apply verify_direct_pointC_announcement transcript H pubkey proof state
  exact (encoded_point_identity_iff announcement).mpr rfl

/-- A zero honest nonce is rejected. No assumption about the response, witness, key guard
or generator nonzeroness is needed for this rejection. -/
theorem honest_zero_nonce_rejected (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (h : Edwards.RistrettoGroup) (nonce : ZMod L)
    (announcement : EncodedPoint proof.Y (nonce • h)) (zeroNonce : nonce = 0) :
    (proof.verifyDirect transcript H pubkey state).1 ≠ .ok () := by
  apply verify_direct_encoded_zero_rejected transcript H pubkey proof state
  simpa only [zeroNonce, zero_smul] using announcement

/-- The algebraic witness permits a zero public key. Its exact source guard rejects even
if every subsequent honest formula would satisfy the documented equation. -/
theorem honest_zero_witness_rejected (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (h p : Edwards.RistrettoGroup) (witness : ZMod L)
    (pubkeyRep : RistrettoRep pubkey p) (keyRelation : R h p witness)
    (zeroWitness : witness = 0) :
    proof.verifyDirect transcript H pubkey state =
      (.error ⟨.IdentityPoint⟩,
        PubkeyValidityProof.prepare (PubkeyVerifierBackend.direct transcript H) pubkey state) := by
  apply verify_direct_pointC_key transcript H pubkey proof state
  apply (ristretto_is_identity_iff pubkeyRep).mpr
  simpa only [R, zeroWitness, zero_smul] using keyRelation

/-- A concrete honest zero-nonce proof exists for every transcript provider and nonzero
represented generator. Its announcement and response use the direct source operations;
the honest equation holds, but validation rejects with the source error and exact state.
The witness is one, corresponding to the valid secret one in the Rust constructor. -/
theorem exists_honest_zero_nonce_rejection (transcript : PubkeyTranscript)
    (H : RistrettoPoint) (h : Edwards.RistrettoGroup) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (nonzeroGenerator : h ≠ 0) :
    ∃ proof : PubkeyValidityProof,
      proof.z.WF ∧ EncodedPoint proof.Y ((0 : ZMod L) • h) ∧
      scalarToField proof.z = directChallenge transcript H proof H state * 1 + 0 ∧
      accepts h h ((0 : ZMod L) • h) (directChallenge transcript H proof H state)
        (scalarToField proof.z) ∧
      proof.verifyDirect transcript H H state =
        (.error ⟨.Transcript .ValidationError⟩,
          PubkeyValidityProof.prepare (PubkeyVerifierBackend.direct transcript H) H state) := by
  let announcement := RistrettoPoint.scalarMul Scalar.ZERO H
  have announcementRep : RistrettoRep announcement ((0 : ZMod L) • h) := by
    simpa only [announcement, scalar_zero_value] using
      ristretto_scalar_mul_rep Scalar.ZERO generatorRep scalar_zero_wf
  let prefixProof : PubkeyValidityProof := ⟨announcement.compress, Scalar.ZERO⟩
  let backend := PubkeyVerifierBackend.direct transcript H
  let challenge := (PubkeyValidityProof.challenge backend prefixProof
    (PubkeyValidityProof.prepare backend H state)).1
  let proof : PubkeyValidityProof :=
    ⟨announcement.compress, Scalar.add (Scalar.mul challenge Scalar.ONE) Scalar.ZERO⟩
  have responseValue : scalarToField proof.z =
      directChallenge transcript H proof H state * 1 + 0 := by
    change scalarToField (Scalar.add (Scalar.mul challenge Scalar.ONE) Scalar.ZERO) = _
    rw [scalar_add_value _ _ (scalar_mul_wf _ _) scalar_zero_wf,
      scalar_mul_value, scalar_one_value, scalar_zero_value]
    rw [directChallenge_eq_of_same_announcement transcript H H proof prefixProof state rfl]
    rfl
  refine ⟨proof, scalar_add_wf _ _ (scalar_mul_wf _ _) scalar_zero_wf,
    encoded_point_compress announcementRep, responseValue, ?_, ?_⟩
  · rw [responseValue]
    exact completeness h h 1 (by simp [R]) _ 0
  · apply verify_direct_identity_announcement_state transcript H H proof state
    · have identity := ristretto_is_identity_iff generatorRep
      simpa only [Bool.eq_false_iff] using (not_congr identity).mpr nonzeroGenerator
    · exact (encoded_point_identity_iff
        (encoded_point_compress announcementRep)).mpr (zero_smul _ _)

end Solanalib.Math.SolanaZkSdk.PubkeyValidity
