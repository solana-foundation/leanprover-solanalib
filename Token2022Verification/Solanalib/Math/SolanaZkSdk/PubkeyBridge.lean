import Solanalib.Math.Curve25519Dalek.ScalarBridge
import Solanalib.Math.SolanaZkSdk.PubkeyValidity
import Solanalib.Specs.SolanaZkSdk.PubkeyValidity

/-!
# Direct pubkey verifier and the existing Dalek mathematics

The byte-to-field interpretation is fixed. For an arbitrary backend, point interpretation,
identity testing and the exact three-term MSM law are explicit obligations. Under those
obligations the verifier has the documented acceptance equation, and the existing completeness
and special-soundness proofs apply. `PubkeyDirect` proves point A for the concrete serial Dalek
implementation on valid representations, with no identity-test or MSM correctness assumption.
Neither module proves Rust-body equivalence or verifies the Rust proof generator.
-/

namespace Solanalib.Math.SolanaZkSdk.PubkeyValidity

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk

/-- The field value of the challenge actually computed by the direct verifier. -/
def observedChallenge (backend : PubkeyVerifierBackend) (proof : PubkeyValidityProof)
    (pubkey : backend.Point) (transcript : backend.Transcript) : ZMod L :=
  scalarToField (PubkeyValidityProof.challenge backend proof
    (PubkeyValidityProof.prepare backend pubkey transcript)).1

/-- The exact identity-test interpretation needed by the acceptance and rejection results. -/
def IdentityCorrect (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup) : Prop :=
  ∀ point, backend.isIdentity point = true ↔ toGroup point = 0

/-- The source MSM interpretation for this invocation and its actual decoded point.
The obligation includes the concrete scalar negations. Source scalar and point validity
conditions belong in a proof of this obligation; they are not independent algebraic premises.
This formulation does not require correctness on arbitrary invalid stored representations. -/
def MsmCorrect (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup) (proof : PubkeyValidityProof)
    (pubkey : backend.Point) (transcript : backend.Transcript) : Prop :=
  ∀ Y, backend.decompress proof.Y = some Y →
    toGroup (backend.vartimeMultiscalarMul
      #v[proof.z, Solanalib.Specs.Curve25519Dalek.Scalar.neg
        (PubkeyValidityProof.challenge backend proof
          (PubkeyValidityProof.prepare backend pubkey transcript)).1,
        Solanalib.Specs.Curve25519Dalek.Scalar.neg Solanalib.Specs.Curve25519Dalek.Scalar.ONE]
      #v[backend.H, pubkey, Y]) =
        scalarToField proof.z • toGroup backend.H -
          observedChallenge backend proof pubkey transcript • toGroup pubkey - toGroup Y

/-- Once source guards and decoding pass, direct acceptance is equivalent to the existing
pubkey equation, under precisely the identity and MSM interpretation obligations. -/
theorem verify_ok_iff_accepts (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup)
    (identity : IdentityCorrect backend toGroup)
    (proof : PubkeyValidityProof) (pubkey Y : backend.Point) (transcript : backend.Transcript)
    (msm : MsmCorrect backend toGroup proof pubkey transcript)
    (nonidentity : backend.isIdentity pubkey = false)
    (nonzeroEncoding : proof.Y ≠ PubkeyValidityProof.compressedIdentity)
    (decoded : backend.decompress proof.Y = some Y) :
    (PubkeyValidityProof.verify backend proof pubkey transcript).1 = .ok () ↔
      accepts (toGroup backend.H) (toGroup pubkey) (toGroup Y)
        (observedChallenge backend proof pubkey transcript) (scalarToField proof.z) := by
  rw [PubkeyValidityProof.verify_ok_iff_msm_identity backend proof pubkey Y transcript
    nonidentity nonzeroEncoding decoded, identity, msm Y decoded]
  simp only [accepts]
  rw [sub_eq_zero]
  exact eq_comm

/-- Acceptance exposes both successful guards and an actual decoded announcement satisfying
the documented equation. No successful decoding is assumed in this direction. -/
theorem verify_ok_iff_conditions (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup)
    (identity : IdentityCorrect backend toGroup)
    (proof : PubkeyValidityProof) (pubkey : backend.Point) (transcript : backend.Transcript)
    (msm : MsmCorrect backend toGroup proof pubkey transcript) :
    (PubkeyValidityProof.verify backend proof pubkey transcript).1 = .ok () ↔
      backend.isIdentity pubkey = false ∧
      proof.Y ≠ PubkeyValidityProof.compressedIdentity ∧
      ∃ Y, backend.decompress proof.Y = some Y ∧
        accepts (toGroup backend.H) (toGroup pubkey) (toGroup Y)
          (observedChallenge backend proof pubkey transcript) (scalarToField proof.z) := by
  cases keyIdentity : backend.isIdentity pubkey with
  | true => simp [PubkeyValidityProof.verify, keyIdentity]
  | false =>
    by_cases encodingIdentity : proof.Y = PubkeyValidityProof.compressedIdentity
    · simp [PubkeyValidityProof.verify, keyIdentity, encodingIdentity]
    · cases decoded : backend.decompress proof.Y with
      | none =>
        simp [PubkeyValidityProof.verify, keyIdentity, Vector.toList_inj,
          encodingIdentity, decoded]
      | some Y =>
        simpa [keyIdentity, encodingIdentity, decoded] using
          verify_ok_iff_accepts backend toGroup identity proof pubkey Y transcript msm
            keyIdentity encodingIdentity decoded

/-- Mathematical identity keys reject with the prepared transcript state.
Only identity-test correctness is needed; there is no MSM premise on this path. -/
theorem verify_reject_of_zero_key (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup)
    (identity : IdentityCorrect backend toGroup)
    (proof : PubkeyValidityProof) (pubkey : backend.Point) (transcript : backend.Transcript)
    (zeroKey : toGroup pubkey = 0) :
    PubkeyValidityProof.verify backend proof pubkey transcript =
      (.error ⟨.IdentityPoint⟩, PubkeyValidityProof.prepare backend pubkey transcript) :=
  PubkeyValidityProof.verify_reject_of_identity backend proof pubkey transcript
    ((identity pubkey).2 zeroKey)

/-- The reused completeness theorem proves acceptance of the honest algebraic formulas,
provided the source guards and decoding pass. The challenge is the one actually computed by
this transcript execution. This does not verify the Rust prover or a hash-to-group generator. -/
theorem verify_ok_of_honest_formulas (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup)
    (identity : IdentityCorrect backend toGroup)
    (proof : PubkeyValidityProof) (pubkey Y : backend.Point) (transcript : backend.Transcript)
    (msm : MsmCorrect backend toGroup proof pubkey transcript)
    (nonidentity : backend.isIdentity pubkey = false)
    (nonzeroEncoding : proof.Y ≠ PubkeyValidityProof.compressedIdentity)
    (decoded : backend.decompress proof.Y = some Y) (w y : ZMod L)
    (keyRelation : R (toGroup backend.H) (toGroup pubkey) w)
    (announcement : toGroup Y = y • toGroup backend.H)
    (response : scalarToField proof.z =
      observedChallenge backend proof pubkey transcript * w + y) :
    (PubkeyValidityProof.verify backend proof pubkey transcript).1 = .ok () := by
  apply (verify_ok_iff_accepts backend toGroup identity proof pubkey Y transcript msm
    nonidentity nonzeroEncoding decoded).2
  rw [announcement, response]
  exact completeness (toGroup backend.H) (toGroup pubkey) w keyRelation _ y

/-- Two accepting executions with the same announcement and distinct observed challenges
give the existing response-difference extractor. Each MSM obligation is scoped to its run. -/
theorem relation_of_two_accepting_runs (backend : PubkeyVerifierBackend)
    (toGroup : backend.Point → Edwards.RistrettoGroup)
    (identity : IdentityCorrect backend toGroup)
    (left right : PubkeyValidityProof) (pubkey : backend.Point)
    (leftTranscript rightTranscript : backend.Transcript)
    (leftMsm : MsmCorrect backend toGroup left pubkey leftTranscript)
    (rightMsm : MsmCorrect backend toGroup right pubkey rightTranscript)
    (sameAnnouncement : left.Y = right.Y)
    (distinctChallenges : observedChallenge backend left pubkey leftTranscript ≠
      observedChallenge backend right pubkey rightTranscript)
    (leftAccepted : (PubkeyValidityProof.verify backend left pubkey leftTranscript).1 = .ok ())
    (rightAccepted : (PubkeyValidityProof.verify backend right pubkey rightTranscript).1 = .ok ()) :
    R (toGroup backend.H) (toGroup pubkey)
      (extract (observedChallenge backend left pubkey leftTranscript)
        (observedChallenge backend right pubkey rightTranscript)
        (scalarToField left.z) (scalarToField right.z)) := by
  obtain ⟨_, _, Y, leftDecoded, leftEquation⟩ :=
    (verify_ok_iff_conditions backend toGroup identity left pubkey leftTranscript leftMsm).1
      leftAccepted
  obtain ⟨_, _, Y', rightDecoded, rightEquation⟩ :=
    (verify_ok_iff_conditions backend toGroup identity right pubkey rightTranscript rightMsm).1
      rightAccepted
  have samePoint : Y = Y' := Option.some.inj (by
    rw [← leftDecoded, sameAnnouncement, rightDecoded])
  subst Y'
  exact special_soundness (toGroup backend.H) (toGroup pubkey) (toGroup Y) _ _ _ _
    distinctChallenges leftEquation rightEquation

end Solanalib.Math.SolanaZkSdk.PubkeyValidity
