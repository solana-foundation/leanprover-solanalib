import Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2Arithmetic
import Solanalib.Math.SolanaZkSdk.GroupedValidity2

/-!
# Direct batched two-handle validity: A–D

The combined-instance equations and batching proof reuse the existing batching mathematics.
The wrapper is connected to the proved direct Dalek operations.
An accepting family in A fixes both batching and primary challenges while varying the
folding weight.
B needs one execution and admits zero challenges.
-/

namespace Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2

attribute [local irreducible] scalarToField RistrettoPoint.isIdentity

/-- The documented equations are the unbatched equations at the combined instance. -/
def accepts (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 : RistrettoGroup)
    (t c zr zx : ZMod L) : Prop :=
  GroupedValidity2.accepts G H Pf Ps (Clo + t • Chi) (Dflo + t • Dfhi)
    (Dslo + t • Dshi) Y0 Y1 Y2 c zr zx

/-- The source fold at the combined instance, including identity combinations. -/
def foldedResidual (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 : RistrettoGroup)
    (t c w zr zx : ZMod L) : RistrettoGroup :=
  GroupedValidity2.foldedResidual G H Pf Ps (Clo + t • Chi) (Dflo + t • Dfhi)
    (Dslo + t • Dshi) Y0 Y1 Y2 c w zr zx

/-- Component witnesses combine for every batching challenge; zero is not excluded. -/
theorem batch_witness (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (xlo rlo xhi rhi t : ZMod L)
    (low : GroupedValidity2.R G H Pf Ps Clo Dflo Dslo xlo rlo)
    (high : GroupedValidity2.R G H Pf Ps Chi Dfhi Dshi xhi rhi) :
    GroupedValidity2.R G H Pf Ps (Clo + t • Chi) (Dflo + t • Dfhi)
      (Dslo + t • Dshi) (xlo + t * xhi) (rlo + t * rhi) := by
  obtain ⟨hClo, hDflo, hDslo⟩ := low
  obtain ⟨hChi, hDfhi, hDshi⟩ := high
  refine ⟨?_, ?_, ?_⟩
  · rw [hClo, hChi]
    module
  · rw [hDflo, hDfhi]
    module
  · rw [hDslo, hDshi]
    module

/-- **D, algebra:** all honest equations hold, with unrestricted batching and nonce scalars. -/
theorem completeness (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (xlo rlo xhi rhi t c yr yx : ZMod L)
    (low : GroupedValidity2.R G H Pf Ps Clo Dflo Dslo xlo rlo)
    (high : GroupedValidity2.R G H Pf Ps Chi Dfhi Dshi xhi rhi) :
    accepts G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi (yr • H + yx • G) (yr • Pf) (yr • Ps)
      t c (c * (rlo + t * rhi) + yr) (c * (xlo + t * xhi) + yx) :=
  GroupedValidity2.completeness G H Pf Ps (Clo + t • Chi) (Dflo + t • Dfhi)
    (Dslo + t • Dshi) (xlo + t * xhi) (rlo + t * rhi)
    (batch_witness G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi xlo rlo xhi rhi t low high) c yr yx

/-- The field value of the total successful-path batching prefix. -/
def observedT (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : ZMod L :=
  scalarToField (batchChallenge transcript statement state).1

/-- The inner primary challenge of the total successful-path batched prefix. -/
def observedC (transcript : SigmaTranscript) (proof : Proof) (statement : Statement)
    (state : transcript.State) : ZMod L :=
  GroupedValidity2.observedC transcript proof.inner (batchChallenge transcript statement state).2

/-- The inner folding weight of that same total prefix. -/
def observedW (transcript : SigmaTranscript) (proof : Proof) (statement : Statement)
    (state : transcript.State) : ZMod L :=
  GroupedValidity2.observedW transcript proof.inner (batchChallenge transcript statement state).2

/-- The proved source arithmetic provides the representation expected by `verify_direct`. -/
theorem combine_rep (statement : Statement) (t : Scalar.Value)
    (Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi) (ht : t.WF) :
    GroupedValidity2.StatementRep (combine statement t) Pf Ps
      (Clo + scalarToField t • Chi) (Dflo + scalarToField t • Dfhi)
      (Dslo + scalarToField t • Dshi) := by
  obtain ⟨hf, hs, hc, hdf, hds⟩ :=
    combine_reps statement t Pf Ps Clo Chi Dflo Dfhi Dslo Dshi rep ht
  exact ⟨hf, hs, hc, hdf, hds⟩

/-- Decoding plus the direct Dalek laws characterize acceptance by exactly the source guards
and combined residual. In particular, the combined commitment has no identity guard. -/
theorem verify_ok_iff_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (decoded : GroupedValidity2.Decoded proof.inner Y0 Y1 Y2) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧
      Sigma.isIdentityEncoding proof.inner.Y0 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y1 = false ∧
      foldedResidual G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
        (observedT transcript statement state) (observedC transcript proof statement state)
        (observedW transcript proof statement state)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
  have wrapper : (verify transcript generators proof statement state).1 = .ok () ↔
      publicIdentity statement = false ∧
      (Solanalib.Specs.SolanaZkSdk.GroupedValidity2.verifyDirect transcript generators proof.inner
        (combine statement (batchChallenge transcript statement state).1)
        (batchChallenge transcript statement state).2).1 = .ok () := by
    cases guard : publicIdentity statement <;> simp [verify, guard]
  rw [wrapper, public_guard_false_iff statement Pf Clo Chi rep.Pf rep.Clo rep.Chi]
  rw [GroupedValidity2.verifyDirect_ok_iff_folded transcript generators proof.inner
    (combine statement (batchChallenge transcript statement state).1)
    (batchChallenge transcript statement state).2 G H Pf Ps
    (Clo + observedT transcript statement state • Chi)
    (Dflo + observedT transcript statement state • Dfhi)
    (Dslo + observedT transcript statement state • Dshi) Y0 Y1 Y2 gRep hRep
    (combine_rep statement _ Pf Ps Clo Chi Dflo Dfhi Dslo Dshi rep
      (batch_challenge_wf transcript statement state)) zrValid zxValid decoded]
  change (Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0) ∧ _ ↔ _
  simp only [foldedResidual, observedC, observedW, and_assoc]

/-- **B:** the documented equations imply acceptance under precisely the source guards.
All three challenges may be zero, and the combined commitment may be the identity. -/
theorem verify_ok_of_accepts (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (decoded : GroupedValidity2.Decoded proof.inner Y0 Y1 Y2)
    (firstKey : Pf ≠ 0) (lowCommitment : Clo ≠ 0) (highCommitment : Chi ≠ 0)
    (firstAnnouncement : Sigma.isIdentityEncoding proof.inner.Y0 = false)
    (secondAnnouncement : Sigma.isIdentityEncoding proof.inner.Y1 = false)
    (checked : accepts G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
      (observedT transcript statement state) (observedC transcript proof statement state)
      (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)) :
    (verify transcript generators proof statement state).1 = .ok () := by
  apply (verify_ok_iff_folded transcript generators proof statement state G H Pf Ps Clo Chi
    Dflo Dfhi Dslo Dshi Y0 Y1 Y2 gRep hRep rep zrValid zxValid decoded).mpr
  refine ⟨firstKey, lowCommitment, highCommitment, firstAnnouncement, secondAnnouncement, ?_⟩
  exact GroupedValidity2.accepts_imp_folded G H Pf Ps _ _ _ Y0 Y1 Y2
    (observedC transcript proof statement state) (observedW transcript proof statement state)
    (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) checked

/-- **A, one execution:** acceptance supplies all decodes, all implemented guards and the
actual folded equation. Announcement decoding is a conclusion, not an assumption. -/
theorem verify_ok_imp_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (accepted : (verify transcript generators proof statement state).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup,
      GroupedValidity2.Decoded proof.inner Y0 Y1 Y2 ∧
      Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧
      Sigma.isIdentityEncoding proof.inner.Y0 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y1 = false ∧
      foldedResidual G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
        (observedT transcript statement state) (observedC transcript proof statement state)
        (observedW transcript proof statement state)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
  have direct :=
    (Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2.verify_ok_iff
      transcript generators proof statement state).mp accepted
  obtain ⟨_, _, raw0, raw1, raw2, d0, d1, d2, _⟩ :=
    (Solanalib.Specs.SolanaZkSdk.GroupedValidity2.verifyDirect_ok_iff transcript generators
      proof.inner (combine statement (batchChallenge transcript statement state).1)
      (batchChallenge transcript statement state).2).mp direct.2.2.2
  obtain ⟨Y0, rep0⟩ := ristretto_decompress_rep proof.inner.Y0 raw0 d0
  obtain ⟨Y1, rep1⟩ := ristretto_decompress_rep proof.inner.Y1 raw1 d1
  obtain ⟨Y2, rep2⟩ := ristretto_decompress_rep proof.inner.Y2 raw2 d2
  have decoded : GroupedValidity2.Decoded proof.inner Y0 Y1 Y2 :=
    ⟨raw0, raw1, raw2, d0, d1, d2, rep0, rep1, rep2⟩
  exact ⟨Y0, Y1, Y2, decoded, (verify_ok_iff_folded transcript generators proof statement state
    G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 gRep hRep rep zrValid zxValid decoded).mp
      accepted⟩

/-- **A, documented equations:** three accepting executions at fixed batching and primary
challenges recover every combined-instance equation. Distinct folding weights may include zero.
This experiment does not conclude validity of each component at only one batching challenge. -/
theorem accepts_of_verify_ok (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state0 state1 state2 : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (t1 : observedT transcript statement state1 = observedT transcript statement state0)
    (t2 : observedT transcript statement state2 = observedT transcript statement state0)
    (c1 : observedC transcript proof statement state1 =
      observedC transcript proof statement state0)
    (c2 : observedC transcript proof statement state2 =
      observedC transcript proof statement state0)
    (w01 : observedW transcript proof statement state0 ≠
      observedW transcript proof statement state1)
    (w02 : observedW transcript proof statement state0 ≠
      observedW transcript proof statement state2)
    (w12 : observedW transcript proof statement state1 ≠
      observedW transcript proof statement state2)
    (accepted0 : (verify transcript generators proof statement state0).1 = .ok ())
    (accepted1 : (verify transcript generators proof statement state1).1 = .ok ())
    (accepted2 : (verify transcript generators proof statement state2).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup,
      GroupedValidity2.Decoded proof.inner Y0 Y1 Y2 ∧
      accepts G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
        (observedT transcript statement state0) (observedC transcript proof statement state0)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) := by
  obtain ⟨Y0, Y1, Y2, decoded, facts0⟩ := verify_ok_imp_folded transcript generators proof
    statement state0 G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi gRep hRep rep zrValid zxValid accepted0
  have facts1 := (verify_ok_iff_folded transcript generators proof statement state1
    G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 gRep hRep rep zrValid zxValid decoded).mp
      accepted1
  have facts2 := (verify_ok_iff_folded transcript generators proof statement state2
    G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 gRep hRep rep zrValid zxValid decoded).mp
      accepted2
  have fold0 := facts0.2.2.2.2.2
  have fold1 := facts1.2.2.2.2.2
  have fold2 := facts2.2.2.2.2.2
  rw [t1, c1] at fold1
  rw [t2, c2] at fold2
  refine ⟨Y0, Y1, Y2, decoded, ?_⟩
  exact GroupedValidity2.accepts_of_folded G H Pf Ps _ _ _ Y0 Y1 Y2
    (observedC transcript proof statement state0)
    (observedW transcript proof statement state0) (observedW transcript proof statement state1)
    (observedW transcript proof statement state2)
    (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)
    w01 w02 w12 fold0 fold1 fold2

end Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2
