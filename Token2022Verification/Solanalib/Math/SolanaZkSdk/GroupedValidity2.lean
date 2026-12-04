import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.RistrettoMsm
import Solanalib.Math.SolanaZkSdk.SigmaCommon
import Solanalib.Math.SolanaZkSdk.Vandermonde
import Solanalib.Specs.SolanaZkSdk.GroupedValidity2

/-!
# Direct grouped validity with two handles: A–D

The algebraic statements reuse the existing grouped-validity mathematics.
The concrete bridge uses the source ten-term Straus operation and the actual reduced
transcript challenges. Honest formulas include every nonce, zero opening, zero value,
zero second public key and zero handle. Source guard failures remain visible in D.
-/

namespace Solanalib.Math.SolanaZkSdk.GroupedValidity2

open Curve25519Dalek Curve25519Dalek.Edwards
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.GroupedValidity2
open Solanalib.Specs.Curve25519Dalek

attribute [local irreducible] Scalar.mul Scalar.neg
  RistrettoPoint.vartimeMultiscalarMulN scalarToField RistrettoRep

/-- The commitment and handles are formed from the same unrestricted opening. -/
def R (G H Pf Ps C Df Ds : RistrettoGroup) (x r : ZMod L) : Prop :=
  C = x • G + r • H ∧ Df = r • Pf ∧ Ds = r • Ps

/-- The three documented equations, before the source identity guards. -/
def accepts (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup) (c zr zx : ZMod L) : Prop :=
  Y0 = zr • H + zx • G - c • C ∧
  Y1 = zr • Pf - c • Df ∧ Y2 = zr • Ps - c • Ds

/-- The exact source ten-term linear combination, including the source signs. -/
def foldedResidual (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (c w zr zx : ZMod L) : RistrettoGroup :=
  zr • H + zx • G + (-c) • C + (-1 : ZMod L) • Y0 +
    (w * zr) • Pf + (-w * c) • Df + (-w) • Y1 +
    (w * w * zr) • Ps + (-(w * w) * c) • Ds + (-(w * w)) • Y2

/-- Each documented equation contributes one coefficient of the source fold. -/
theorem foldedResidual_eq (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (c w zr zx : ZMod L) :
    foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2 c w zr zx =
      (zr • H + zx • G - c • C - Y0) + w • (zr • Pf - c • Df - Y1) +
      (w * w) • (zr • Ps - c • Ds - Y2) := by
  unfold foldedResidual
  module

/-- **B, algebra:** every documented equation makes the fold zero at every weight. -/
theorem accepts_imp_folded (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (c w zr zx : ZMod L) (valid : accepts G H Pf Ps C Df Ds Y0 Y1 Y2 c zr zx) :
    foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2 c w zr zx = 0 := by
  obtain ⟨h0, h1, h2⟩ := valid
  rw [foldedResidual_eq, h0, h1, h2]
  module

/-- **A, algebra:** three distinct weights recover the documented equations.
No weight or primary challenge is assumed nonzero. -/
theorem accepts_of_folded (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (c w1 w2 w3 zr zx : ZMod L) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (e1 : foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2 c w1 zr zx = 0)
    (e2 : foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2 c w2 zr zx = 0)
    (e3 : foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2 c w3 zr zx = 0) :
    accepts G H Pf Ps C Df Ds Y0 Y1 Y2 c zr zx := by
  rw [foldedResidual_eq] at e1 e2 e3
  obtain ⟨h0, h1, h2⟩ := vandermonde3 h12 h13 h23 e1 e2 e3
  exact ⟨(sub_eq_zero.mp h0).symm, (sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm⟩

/-- **D, algebra:** all honest equations hold for all nonces, including cancellation. -/
theorem completeness (G H Pf Ps C Df Ds : RistrettoGroup) (x r : ZMod L)
    (witness : R G H Pf Ps C Df Ds x r) (c yr yx : ZMod L) :
    accepts G H Pf Ps C Df Ds (yr • H + yx • G) (yr • Pf) (yr • Ps)
      c (c * r + yr) (c * x + yx) := by
  obtain ⟨hC, hDf, hDs⟩ := witness
  refine ⟨?_, ?_, ?_⟩
  · rw [hC]
    module
  · rw [hDf]
    module
  · rw [hDs]
    module

/-- Valid raw public-point representations. Zero values are allowed in every field. -/
structure StatementRep (statement : Statement) (Pf Ps C Df Ds : RistrettoGroup) : Prop where
  pf : RistrettoRep statement.Pf Pf
  ps : RistrettoRep statement.Ps Ps
  commitment : RistrettoRep statement.C C
  df : RistrettoRep statement.Df Df
  ds : RistrettoRep statement.Ds Ds

/-- Successful direct decoding with its mathematical meanings; no guard is included. -/
def Decoded (proof : Proof) (Y0 Y1 Y2 : RistrettoGroup) : Prop :=
  ∃ raw0 raw1 raw2 : RistrettoPoint,
    RistrettoPoint.decompress proof.Y0 = some raw0 ∧
    RistrettoPoint.decompress proof.Y1 = some raw1 ∧
    RistrettoPoint.decompress proof.Y2 = some raw2 ∧
    RistrettoRep raw0 Y0 ∧ RistrettoRep raw1 Y1 ∧ RistrettoRep raw2 Y2

/-- The actual scalar sequence has canonical representations after every multiplication. -/
theorem msmScalars_wf (proof : Proof) (c w : Scalar.Value)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    ∀ i : Fin 10, (msmScalars proof c w)[i.val].WF := by
  intro i
  fin_cases i
  · exact zrValid
  · exact zxValid
  · exact scalar_neg_wf c
  · exact scalar_neg_wf Scalar.ONE
  · exact scalar_mul_wf w proof.zr
  · exact scalar_mul_wf (Scalar.neg w) c
  · exact scalar_neg_wf w
  · exact scalar_mul_wf (Scalar.mul w w) proof.zr
  · exact scalar_mul_wf (Scalar.neg (Scalar.mul w w)) c
  · exact scalar_neg_wf (Scalar.mul w w)

private theorem sum_ten (a b c d e f g h i j : ZMod L)
    (A B C D E F G H I J : RistrettoGroup) :
    (∑ k : Fin 10, (![a, b, c, d, e, f, g, h, i, j] k) •
      (![A, B, C, D, E, F, G, H, I, J] k)) =
      a • A + b • B + c • C + d • D + e • E + f • F + g • G + h • H + i • I + j • J := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero]
  abel

/-- The source MSM denotes exactly the source fold, using proved Dalek operation laws. -/
theorem check_rep (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (raw0 raw1 raw2 : RistrettoPoint) (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (c w : Scalar.Value) (gRep : RistrettoRep generators.G G)
    (hRep : RistrettoRep generators.H H) (statementRep : StatementRep statement Pf Ps C Df Ds)
    (y0Rep : RistrettoRep raw0 Y0) (y1Rep : RistrettoRep raw1 Y1)
    (y2Rep : RistrettoRep raw2 Y2) (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    RistrettoRep (check generators proof statement raw0 raw1 raw2 c w)
      (foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (scalarToField c) (scalarToField w) (scalarToField proof.zr) (scalarToField proof.zx)) := by
  let values : Fin 10 → RistrettoGroup := ![H, G, C, Y0, Pf, Df, Y1, Ps, Ds, Y2]
  have points : ∀ i : Fin 10,
      RistrettoRep (msmPoints generators statement raw0 raw1 raw2)[i.val] (values i) := by
    intro i
    fin_cases i
    · exact hRep
    · exact gRep
    · exact statementRep.commitment
    · exact y0Rep
    · exact statementRep.pf
    · exact statementRep.df
    · exact y1Rep
    · exact statementRep.ps
    · exact statementRep.ds
    · exact y2Rep
  have result := ristretto_msm_repN (msmScalars proof c w)
    (msmPoints generators statement raw0 raw1 raw2) values points
    (msmScalars_wf proof c w zrValid zxValid)
  let cf := scalarToField c
  let wf := scalarToField w
  let zrf := scalarToField proof.zr
  let zxf := scalarToField proof.zx
  let coefficients : Fin 10 → ZMod L :=
    ![zrf, zxf, -cf, -1, wf * zrf, -wf * cf, -wf,
      wf * wf * zrf, -(wf * wf) * cf, -(wf * wf)]
  have scalarNeg : ∀ s : Scalar.Value, scalarToField (Scalar.neg s) = -scalarToField s :=
    fun s => (scalar_neg_value s).2
  have coefficientsEq : ∀ i : Fin 10,
      scalarToField (msmScalars proof c w)[i.val] = coefficients i := by
    intro i
    fin_cases i <;>
      simp only [msmScalars, msmScalarsWithWeights, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        scalar_mul_value, scalarNeg, scalar_one_value]
    all_goals rfl
  have replaced : (∑ i : Fin 10, scalarToField (msmScalars proof c w)[i.val] • values i) =
      ∑ i : Fin 10, coefficients i • values i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coefficientsEq i]
  have sumEq : (∑ i : Fin 10, coefficients i • values i) =
      foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (scalarToField c) (scalarToField w) (scalarToField proof.zr) (scalarToField proof.zx) := by
    exact sum_ten zrf zxf (-cf) (-1) (wf * zrf) (-wf * cf) (-wf)
      (wf * wf * zrf) (-(wf * wf) * cf) (-(wf * wf)) H G C Y0 Pf Df Y1 Ps Ds Y2
  exact (congrArg (RistrettoRep (check generators proof statement raw0 raw1 raw2 c w))
    (replaced.trans sumEq)).mp result

/-- The mathematical challenge values of the total successful-path transcript prefix. -/
def observedC (T : SigmaTranscript) (proof : Proof) (state : T.State) : ZMod L :=
  scalarToField (challenges T proof state).1

/-- The folding challenge of that same prefix. -/
def observedW (T : SigmaTranscript) (proof : Proof) (state : T.State) : ZMod L :=
  scalarToField (challenges T proof state).2.1

/-- Direct acceptance is exactly the byte guards and folded equation. No public-point
nonidentity hypothesis is introduced by this crate-local bridge. -/
theorem verifyDirect_ok_iff_folded (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (decoded : Decoded proof Y0 Y1 Y2) :
    (verifyDirect T generators proof statement state).1 = .ok () ↔
      Sigma.isIdentityEncoding proof.Y0 = false ∧
      Sigma.isIdentityEncoding proof.Y1 = false ∧
      foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (observedC T proof state) (observedW T proof state)
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  obtain ⟨raw0, raw1, raw2, d0, d1, d2, y0Rep, y1Rep, y2Rep⟩ := decoded
  have identityLaw := ristretto_is_identity_iff (check_rep generators proof statement
    raw0 raw1 raw2 G H Pf Ps C Df Ds Y0 Y1 Y2
    (challenges T proof state).1 (challenges T proof state).2.1
    gRep hRep statementRep y0Rep y1Rep y2Rep zrValid zxValid)
  rw [verifyDirect_ok_iff]
  simp only [d0, d1, d2, Option.some.injEq]
  constructor
  · rintro ⟨guard0, guard1, a, b, d, rfl, rfl, rfl, identity⟩
    exact ⟨guard0, guard1, identityLaw.mp identity⟩
  · rintro ⟨guard0, guard1, zero⟩
    exact ⟨guard0, guard1, raw0, raw1, raw2, rfl, rfl, rfl, identityLaw.mpr zero⟩

/-- **A, one execution:** acceptance itself supplies all successful announcement decodes
and the exact folded equation at the challenges reached by that execution. -/
theorem verifyDirect_pointA (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (accepted : (verifyDirect T generators proof statement state).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup, Decoded proof Y0 Y1 Y2 ∧
      foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (observedC T proof state) (observedW T proof state)
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  obtain ⟨_, _, raw0, raw1, raw2, d0, d1, d2, _⟩ :=
    (verifyDirect_ok_iff T generators proof statement state).mp accepted
  obtain ⟨Y0, y0Rep⟩ := ristretto_decompress_rep proof.Y0 raw0 d0
  obtain ⟨Y1, y1Rep⟩ := ristretto_decompress_rep proof.Y1 raw1 d1
  obtain ⟨Y2, y2Rep⟩ := ristretto_decompress_rep proof.Y2 raw2 d2
  have decoded : Decoded proof Y0 Y1 Y2 :=
    ⟨raw0, raw1, raw2, d0, d1, d2, y0Rep, y1Rep, y2Rep⟩
  refine ⟨Y0, Y1, Y2, decoded, ?_⟩
  exact ((verifyDirect_ok_iff_folded T generators proof statement state
    G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid decoded).mp
      accepted).2.2

/-- **A:** three accepting direct executions at distinct folding weights and the same
primary challenge recover every documented equation, without a decoding premise. -/
theorem verifyDirect_pointA_family (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 3 → T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup) (c : ZMod L)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (commonC : ∀ i, observedC T proof (states i) = c)
    (different : Function.Injective (fun i => observedW T proof (states i)))
    (accepted : ∀ i, (verifyDirect T generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup, Decoded proof Y0 Y1 Y2 ∧
      accepts G H Pf Ps C Df Ds Y0 Y1 Y2 c
        (scalarToField proof.zr) (scalarToField proof.zx) := by
  obtain ⟨Y0, Y1, Y2, decoded, _⟩ := verifyDirect_pointA T generators proof statement
    (states 0) G H Pf Ps C Df Ds gRep hRep statementRep zrValid zxValid (accepted 0)
  have each : ∀ i, foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2 c
      (observedW T proof (states i)) (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
    intro i
    have folded := ((verifyDirect_ok_iff_folded T generators proof statement (states i)
      G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid decoded).mp
        (accepted i)).2.2
    simpa only [commonC i] using folded
  refine ⟨Y0, Y1, Y2, decoded, ?_⟩
  exact accepts_of_folded G H Pf Ps C Df Ds Y0 Y1 Y2 c
    (observedW T proof (states 0)) (observedW T proof (states 1)) (observedW T proof (states 2))
    (scalarToField proof.zr) (scalarToField proof.zx)
    (different.ne (by decide : (0 : Fin 3) ≠ 1))
    (different.ne (by decide : (0 : Fin 3) ≠ 2))
    (different.ne (by decide : (1 : Fin 3) ≠ 2)) (each 0) (each 1) (each 2)

/-- **A:** the public wrapper supplies the direct executions after its exact context hash. -/
theorem verify_pointA (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 3 → T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup) (c : ZMod L)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (commonC : ∀ i, observedC T proof (hashContext T statement (states i)) = c)
    (different : Function.Injective
      (fun i => observedW T proof (hashContext T statement (states i))))
    (accepted : ∀ i, (verify T generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup, Decoded proof Y0 Y1 Y2 ∧
      accepts G H Pf Ps C Df Ds Y0 Y1 Y2 c
        (scalarToField proof.zr) (scalarToField proof.zx) := by
  apply verifyDirect_pointA_family T generators proof statement
    (fun i => hashContext T statement (states i)) G H Pf Ps C Df Ds c
    gRep hRep statementRep zrValid zxValid commonC different
  intro i
  exact ((verify_ok_iff T generators proof statement (states i)).mp (accepted i)).2.2

/-- **B:** the documented check implies direct acceptance under precisely the source
announcement guards, valid decoding and source representation conditions. -/
theorem verifyDirect_pointB (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (decoded : Decoded proof Y0 Y1 Y2)
    (guard0 : Sigma.isIdentityEncoding proof.Y0 = false)
    (guard1 : Sigma.isIdentityEncoding proof.Y1 = false)
    (documented : accepts G H Pf Ps C Df Ds Y0 Y1 Y2
      (observedC T proof state) (scalarToField proof.zr) (scalarToField proof.zx)) :
    (verifyDirect T generators proof statement state).1 = .ok () := by
  apply (verifyDirect_ok_iff_folded T generators proof statement state
    G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid decoded).mpr
  exact ⟨guard0, guard1, accepts_imp_folded G H Pf Ps C Df Ds Y0 Y1 Y2
    (observedC T proof state) (observedW T proof state)
    (scalarToField proof.zr) (scalarToField proof.zx) documented⟩

/-- Public acceptance adds exactly the first-key and commitment guards. -/
theorem verify_ok_iff_folded (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (decoded : Decoded proof Y0 Y1 Y2) :
    (verify T generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ C ≠ 0 ∧ Sigma.isIdentityEncoding proof.Y0 = false ∧
      Sigma.isIdentityEncoding proof.Y1 = false ∧
      foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (observedC T proof (hashContext T statement state))
        (observedW T proof (hashContext T statement state))
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  rw [verify_ok_iff, verifyDirect_ok_iff_folded T generators proof statement _
    G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid decoded]
  simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff statementRep.pf,
    ristretto_is_identity_iff statementRep.commitment]

/-- **B:** public verification accepts every documented check satisfying the actual guards.
The second key, both handles, responses and challenges may all be zero. -/
theorem verify_pointB (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (decoded : Decoded proof Y0 Y1 Y2)
    (guardP : Pf ≠ 0) (guardC : C ≠ 0)
    (guard0 : Sigma.isIdentityEncoding proof.Y0 = false)
    (guard1 : Sigma.isIdentityEncoding proof.Y1 = false)
    (documented : accepts G H Pf Ps C Df Ds Y0 Y1 Y2
      (observedC T proof (hashContext T statement state))
      (scalarToField proof.zr) (scalarToField proof.zx)) :
    (verify T generators proof statement state).1 = .ok () := by
  apply (verify_ok_iff_folded T generators proof statement state
    G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid decoded).mpr
  exact ⟨guardP, guardC, guard0, guard1, accepts_imp_folded G H Pf Ps C Df Ds Y0 Y1 Y2
    (observedC T proof (hashContext T statement state))
    (observedW T proof (hashContext T statement state))
    (scalarToField proof.zr) (scalarToField proof.zx) documented⟩

end Solanalib.Math.SolanaZkSdk.GroupedValidity2
