import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.SolanaZkSdk.PubkeyBridge
import Solanalib.Specs.SolanaZkSdk.PubkeyValidityDirect

/-!
# Point A for the direct public-key validity verifier

The source identity test, decoding, negation and selected three-term Straus implementation
are proved above. Only representation invariants for the stored response, generator and
public key are premises. There is no identity-test or MSM correctness assumption.

The transcript and constructed generator are explicit inputs. The equation refers to the
challenge of this actual execution; it makes no random-oracle or hash-to-group claim.
-/

namespace Solanalib.Math.SolanaZkSdk.PubkeyValidity

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- The field challenge produced by the actual transcript execution of the concrete verifier. -/
def directChallenge (transcript : PubkeyTranscript) (H : RistrettoPoint)
    (proof : PubkeyValidityProof) (pubkey : RistrettoPoint) (state : transcript.State) : ZMod L :=
  observedChallenge (PubkeyVerifierBackend.direct transcript H) proof pubkey state

/-- After the source guards and decoding, acceptance is exactly the documented group equation.
The direct Dalek operation laws discharge the obligations of the abstract bridge. -/
theorem verify_direct_ok_iff_equation (transcript : PubkeyTranscript)
    (H pubkey Y : RistrettoPoint) (h p y : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (announcementRep : RistrettoRep Y y) (responseValid : proof.z.WF)
    (nonidentity : pubkey.isIdentity = false)
    (nonzeroEncoding : proof.Y ≠ PubkeyValidityProof.compressedIdentity)
    (decoded : RistrettoPoint.decompress proof.Y = some Y) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔
      y = scalarToField proof.z • h - directChallenge transcript H proof pubkey state • p := by
  let backend := PubkeyVerifierBackend.direct transcript H
  let c := (PubkeyValidityProof.challenge backend proof
    (PubkeyValidityProof.prepare backend pubkey state)).1
  have msm := ristretto_msm_rep
    #v[proof.z, Scalar.neg c, Scalar.neg Scalar.ONE] #v[H, pubkey, Y] h p y
    generatorRep pubkeyRep announcementRep responseValid (scalar_neg_wf c)
    (scalar_neg_wf Scalar.ONE)
  change (PubkeyValidityProof.verify backend proof pubkey state).1 = .ok () ↔ _
  rw [PubkeyValidityProof.verify_ok_iff_msm_identity backend proof pubkey Y state
    nonidentity nonzeroEncoding decoded]
  change RistrettoPoint.isIdentity (RistrettoPoint.vartimeMultiscalarMul
    #v[proof.z, Scalar.neg c, Scalar.neg Scalar.ONE] #v[H, pubkey, Y]) = true ↔ _
  rw [ristretto_is_identity_iff msm]
  change scalarToField proof.z • h + scalarToField (Scalar.neg c) • p +
    scalarToField (Scalar.neg Scalar.ONE) • y = 0 ↔ _
  rw [(scalar_neg_value c).2, (scalar_neg_value Scalar.ONE).2, scalar_one_value]
  change scalarToField proof.z • h + (-scalarToField c) • p + (-1 : ZMod L) • y = 0 ↔
    y = scalarToField proof.z • h - scalarToField c • p
  simp only [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero]
  exact eq_comm

/-- **Point A:** one accepting direct execution decodes an announcement satisfying
`Y = z • H - c • P`, with `c` the challenge observed in that execution. -/
theorem verify_direct_pointA (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF)
    (accepted : (proof.verifyDirect transcript H pubkey state).1 = .ok ()) :
    ∃ (Y : RistrettoPoint) (y : Edwards.RistrettoGroup),
      RistrettoPoint.decompress proof.Y = some Y ∧ RistrettoRep Y y ∧
      y = scalarToField proof.z • h - directChallenge transcript H proof pubkey state • p := by
  let backend := PubkeyVerifierBackend.direct transcript H
  change (PubkeyValidityProof.verify backend proof pubkey state).1 = .ok () at accepted
  have nonidentity : pubkey.isIdentity = false := by
    cases flag : pubkey.isIdentity with
    | false => rfl
    | true =>
      rw [PubkeyValidityProof.verify_reject_of_identity backend proof pubkey state flag] at accepted
      contradiction
  have nonzeroEncoding : proof.Y ≠ PubkeyValidityProof.compressedIdentity := by
    intro equal
    rw [PubkeyValidityProof.verify_reject_of_compressed_identity backend proof pubkey state
      nonidentity equal] at accepted
    contradiction
  cases decoded : RistrettoPoint.decompress proof.Y with
  | none =>
    rw [PubkeyValidityProof.verify_reject_of_decompression backend proof pubkey state
      nonidentity nonzeroEncoding decoded] at accepted
    contradiction
  | some Y =>
    obtain ⟨y, announcementRep⟩ := ristretto_decompress_rep proof.Y Y decoded
    refine ⟨Y, y, rfl, announcementRep, ?_⟩
    exact (verify_direct_ok_iff_equation transcript H pubkey Y h p y proof state
      generatorRep pubkeyRep announcementRep responseValid nonidentity nonzeroEncoding decoded).mp
      accepted

end Solanalib.Math.SolanaZkSdk.PubkeyValidity
