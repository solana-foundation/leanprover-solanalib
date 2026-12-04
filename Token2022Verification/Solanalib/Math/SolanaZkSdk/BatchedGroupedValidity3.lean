import Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3Arithmetic
import Solanalib.Math.SolanaZkSdk.GroupedValidity3

/-!
# Batched three-handle validity equations and direct verification

The documented check applies the four grouped equations to the affine combination
at the batching challenge.
The batching algebra reuses the existing combined-witness argument.
Validity of both original instances requires additional evidence beyond one batching challenge.

The actual wrapper uses the proved source Dalek operations. Its public guards apply to
both original commitments and admit an identity combined commitment.
Representation obligations and the source guard conditions remain separate throughout.
-/

namespace Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3

attribute [local irreducible] RistrettoPoint.isIdentity

/-- The batching scalar from the total successful-path prefix; an early rejection never draws it. -/
def observedT (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : ZMod L :=
  scalarToField (batchChallenge transcript statement state).1

/-- The primary challenge on the complete successful-path transcript prefix. -/
def observedC (transcript : SigmaTranscript) (proof : Proof) (statement : Statement)
    (state : transcript.State) : ZMod L :=
  GroupedValidity3.directC transcript proof.inner (batchChallenge transcript statement state).2

/-- The folding weight on the same successful-path prefix, with the responses absorbed. -/
def observedW (transcript : SigmaTranscript) (proof : Proof) (statement : Statement)
    (state : transcript.State) : ZMod L :=
  GroupedValidity3.directW transcript proof.inner (batchChallenge transcript statement state).2

/-- The documented check is the base check at the combined instance, including its third handle. -/
def accepts (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3 : RistrettoGroup)
    (t c zr zx : ZMod L) : Prop :=
  GroupedValidity3.accepts G H Pf Ps Pt
    (Clo + t • Chi) (Dflo + t • Dfhi) (Dslo + t • Dshi) (Dtlo + t • Dthi)
    Y0 Y1 Y2 Y3 c zr zx

/-- Both honest component openings combine at every batching challenge, including zero. -/
theorem batch_witness (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (xlo rlo xhi rhi t : ZMod L)
    (lo : GroupedValidity3.R G H Pf Ps Pt Clo Dflo Dslo Dtlo xlo rlo)
    (hi : GroupedValidity3.R G H Pf Ps Pt Chi Dfhi Dshi Dthi xhi rhi) :
    GroupedValidity3.R G H Pf Ps Pt
      (Clo + t • Chi) (Dflo + t • Dfhi) (Dslo + t • Dshi) (Dtlo + t • Dthi)
      (xlo + t * xhi) (rlo + t * rhi) := by
  obtain ⟨hClo, hDflo, hDslo, hDtlo⟩ := lo
  obtain ⟨hChi, hDfhi, hDshi, hDthi⟩ := hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hClo, hChi]; module
  · rw [hDflo, hDfhi]; module
  · rw [hDslo, hDshi]; module
  · rw [hDtlo, hDthi]; module

/-- Algebraic completeness includes zero randomness and cancelling announcements.
This states the equations, not unconditional acceptance by the guarded source verifier. -/
theorem completeness (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (xlo rlo xhi rhi : ZMod L)
    (lo : GroupedValidity3.R G H Pf Ps Pt Clo Dflo Dslo Dtlo xlo rlo)
    (hi : GroupedValidity3.R G H Pf Ps Pt Chi Dfhi Dshi Dthi xhi rhi)
    (t c yr yx : ZMod L) :
    accepts G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi
      (yr • H + yx • G) (yr • Pf) (yr • Ps) (yr • Pt)
      t c (c * (rlo + t * rhi) + yr) (c * (xlo + t * xhi) + yx) :=
  GroupedValidity3.completeness G H Pf Ps Pt _ _ _ _ _ _
    (batch_witness G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi
      xlo rlo xhi rhi t lo hi) c yr yx

/-- Bundle the actual source combination laws for the base direct verifier. -/
theorem combine_statement_rep (statement : Statement) (t : Scalar.Value)
    (Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (ht : t.WF) :
    GroupedValidity3.StatementRep (combine statement t) Pf Ps Pt
      (Clo + scalarToField t • Chi) (Dflo + scalarToField t • Dfhi)
      (Dslo + scalarToField t • Dshi) (Dtlo + scalarToField t • Dthi) := by
  obtain ⟨hf, hs, ht', hC, hDf, hDs, hDt⟩ :=
    combine_reps statement t Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi rep ht
  exact ⟨hf, hs, ht', hC, hDf, hDs, hDt⟩

/-- Direct acceptance is exactly the actual source guards and the combined folded equation. -/
theorem verify_ok_iff_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (decoded : GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧
      Sigma.isIdentityEncoding proof.inner.Y0 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y1 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y2 = false ∧
      GroupedValidity3.foldedResidual G H Pf Ps Pt
        (Clo + observedT transcript statement state • Chi)
        (Dflo + observedT transcript statement state • Dfhi)
        (Dslo + observedT transcript statement state • Dshi)
        (Dtlo + observedT transcript statement state • Dthi) Y0 Y1 Y2 Y3
        (observedC transcript proof statement state) (observedW transcript proof statement state)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
  rw [verify_ok_iff]
  rw [GroupedValidity3.verifyDirect_ok_iff_folded transcript generators proof.inner _ _
    G H Pf Ps Pt _ _ _ _ Y0 Y1 Y2 Y3 gRep hRep
    (combine_statement_rep statement _ Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi rep
      (batch_challenge_wf transcript statement state)) decoded zrValid zxValid]
  simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff rep.Pf,
    ristretto_is_identity_iff rep.Ps, ristretto_is_identity_iff rep.Clo,
    ristretto_is_identity_iff rep.Chi, observedT, observedC, observedW]

/-- **B:** the documented equations imply source acceptance under exactly the implemented guards.
No condition is imposed on a challenge, folding weight, combined point or optional third key. -/
theorem verify_of_accepts (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (decoded : GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (nonidentity : Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0)
    (announcements : Sigma.isIdentityEncoding proof.inner.Y0 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y1 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y2 = false)
    (checked : accepts G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3
      (observedT transcript statement state) (observedC transcript proof statement state)
      (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)) :
    (verify transcript generators proof statement state).1 = .ok () := by
  apply (verify_ok_iff_folded transcript generators proof statement state
    G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3
    gRep hRep rep decoded zrValid zxValid).mpr
  exact ⟨nonidentity.1, nonidentity.2.1, nonidentity.2.2.1, nonidentity.2.2.2,
    announcements.1, announcements.2.1, announcements.2.2,
    GroupedValidity3.accepts_imp_folded G H Pf Ps Pt _ _ _ _ Y0 Y1 Y2 Y3 _ _ _ _ checked⟩

/-- Any accepting source execution supplies all four decoder successes and point representations. -/
theorem decoded_of_verify_ok (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (accepted : (verify transcript generators proof statement state).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3 := by
  have direct := ((verify_ok_iff transcript generators proof statement state).mp accepted).2.2.2.2
  exact GroupedValidity3.decoded_of_finish_ok generators proof.inner _ _ _
    ((Solanalib.Specs.SolanaZkSdk.GroupedValidity3.verifyDirect_ok_iff
      transcript generators proof.inner _ _).mp direct).2.2.2

/-- **A, one run:** acceptance supplies every guard and the exact folded residual, with
announcement decoding derived from the actual successful execution. -/
theorem verify_ok_imp_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (accepted : (verify transcript generators proof statement state).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3 ∧
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧
      Sigma.isIdentityEncoding proof.inner.Y0 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y1 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y2 = false ∧
      GroupedValidity3.foldedResidual G H Pf Ps Pt
        (Clo + observedT transcript statement state • Chi)
        (Dflo + observedT transcript statement state • Dfhi)
        (Dslo + observedT transcript statement state • Dshi)
        (Dtlo + observedT transcript statement state • Dthi) Y0 Y1 Y2 Y3
        (observedC transcript proof statement state) (observedW transcript proof statement state)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
  obtain ⟨Y0, Y1, Y2, Y3, decoded⟩ :=
    decoded_of_verify_ok transcript generators proof statement state accepted
  exact ⟨Y0, Y1, Y2, Y3, decoded,
    (verify_ok_iff_folded transcript generators proof statement state
      G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3
      gRep hRep rep decoded zrValid zxValid).mp accepted⟩

/-- **A:** four accepting runs at fixed batching and primary challenges recover all documented
equations. The four distinct folding weights may include zero. The run family is explicit. -/
theorem verify_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 4 → transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF) (t c : ZMod L)
    (sameBatching : ∀ i, observedT transcript statement (states i) = t)
    (sameChallenge : ∀ i, observedC transcript proof statement (states i) = c)
    (distinctWeights : Function.Injective fun i => observedW transcript proof statement (states i))
    (accepted : ∀ i, (verify transcript generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3 ∧
      accepts G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3 t c
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) := by
  obtain ⟨Y0, Y1, Y2, Y3, decoded⟩ :=
    decoded_of_verify_ok transcript generators proof statement (states 0) (accepted 0)
  have residual (i : Fin 4) :
      GroupedValidity3.foldedResidual G H Pf Ps Pt
        (Clo + t • Chi) (Dflo + t • Dfhi) (Dslo + t • Dshi) (Dtlo + t • Dthi)
        Y0 Y1 Y2 Y3 c (observedW transcript proof statement (states i))
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
    obtain ⟨_, _, _, _, _, _, _, equation⟩ :=
      (verify_ok_iff_folded transcript generators proof statement (states i)
        G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3
        gRep hRep rep decoded zrValid zxValid).mp (accepted i)
    simpa only [sameBatching i, sameChallenge i] using equation
  refine ⟨Y0, Y1, Y2, Y3, decoded, ?_⟩
  exact GroupedValidity3.accepts_of_folded G H Pf Ps Pt _ _ _ _ Y0 Y1 Y2 Y3 c _ _ _ _ _ _
    (distinctWeights.ne (by decide : (0 : Fin 4) ≠ 1))
    (distinctWeights.ne (by decide : (0 : Fin 4) ≠ 2))
    (distinctWeights.ne (by decide : (0 : Fin 4) ≠ 3))
    (distinctWeights.ne (by decide : (1 : Fin 4) ≠ 2))
    (distinctWeights.ne (by decide : (1 : Fin 4) ≠ 3))
    (distinctWeights.ne (by decide : (2 : Fin 4) ≠ 3))
    (residual 0) (residual 1) (residual 2) (residual 3)

end Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3
