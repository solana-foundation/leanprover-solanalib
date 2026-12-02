import Solanalib.Math.Curve25519Dalek.RistrettoMsm
import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.ScalarOperations
import Solanalib.Math.SolanaZkSdk.Vandermonde
import Solanalib.Math.SolanaZkSdk.SigmaCommon
import Solanalib.Math.Curve25519Dalek.RistrettoRoundtrip
import Solanalib.Specs.SolanaZkSdk.GroupedValidity3

/-!
# Direct three-handle grouped validity: equations and acceptance

The documented equations, algebraic completeness and folded residual reuse the
existing grouped-validity mathematics.
All arithmetic is interpreted through proved laws of the direct Dalek implementation.
Representation obligations and identity guards are separate predicates.
The third public key and all handles may be zero.
-/

namespace Solanalib.Math.SolanaZkSdk.GroupedValidity3

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.GroupedValidity3

/-- The witness equations for the commitment and three handles. -/
def R (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup) (x r : ZMod L) : Prop :=
  C = x • G + r • H ∧ Df = r • Pf ∧ Ds = r • Ps ∧ Dt = r • Pt

/-- The four documented verifier equations, without implementation guard restrictions. -/
def accepts (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (c zr zx : ZMod L) : Prop :=
  Y0 = zr • H + zx • G - c • C ∧ Y1 = zr • Pf - c • Df ∧
    Y2 = zr • Ps - c • Ds ∧ Y3 = zr • Pt - c • Dt

/-- The exact source thirteen-term MSM after interpretation in the quotient group. -/
def foldedResidual (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (c w zr zx : ZMod L) : RistrettoGroup :=
  zr • H + zx • G + (-c) • C + (-1 : ZMod L) • Y0 +
    (w * zr) • Pf + (-w * c) • Df + (-w) • Y1 +
    (w * w * zr) • Ps + (-(w * w) * c) • Ds + (-(w * w)) • Y2 +
    (w * (w * w) * zr) • Pt + (-(w * (w * w)) * c) • Dt +
    (-(w * (w * w))) • Y3

/-- The source MSM is the weighted sum of the four documented residuals. -/
theorem foldedResidual_eq (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (c w zr zx : ZMod L) :
    foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c w zr zx =
      (zr • H + zx • G - c • C - Y0) + w • (zr • Pf - c • Df - Y1) +
      (w * w) • (zr • Ps - c • Ds - Y2) +
      (w * w * w) • (zr • Pt - c • Dt - Y3) := by
  unfold foldedResidual
  module

/-- Documented equations force the source residual to vanish for every weight, including zero. -/
theorem accepts_imp_folded (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (c w zr zx : ZMod L)
    (checked : accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c zr zx) :
    foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c w zr zx = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := checked
  rw [foldedResidual_eq, h0, h1, h2, h3]
  module

/-- Four distinct evaluations recover the documented conjunction from the folded equation. -/
theorem accepts_of_folded (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (c w1 w2 w3 w4 zr zx : ZMod L)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4)
    (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (e1 : foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c w1 zr zx = 0)
    (e2 : foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c w2 zr zx = 0)
    (e3 : foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c w3 zr zx = 0)
    (e4 : foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c w4 zr zx = 0) :
    accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c zr zx := by
  rw [foldedResidual_eq] at e1 e2 e3 e4
  obtain ⟨h0, h1, h2, h3⟩ := vandermonde4 h12 h13 h14 h23 h24 h34 e1 e2 e3 e4
  exact ⟨(sub_eq_zero.mp h0).symm, (sub_eq_zero.mp h1).symm,
    (sub_eq_zero.mp h2).symm, (sub_eq_zero.mp h3).symm⟩

/-- Algebraic completeness holds for every nonce pair, including both zero and cancellation. -/
theorem completeness (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup) (x r : ZMod L)
    (witness : R G H Pf Ps Pt C Df Ds Dt x r) (c yr yx : ZMod L) :
    accepts G H Pf Ps Pt C Df Ds Dt (yr • H + yx • G) (yr • Pf) (yr • Ps) (yr • Pt)
      c (c * r + yr) (c * x + yx) := by
  obtain ⟨hC, hf, hs, ht⟩ := witness
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC]; module
  · rw [hf]; module
  · rw [hs]; module
  · rw [ht]; module

/-- Only the semantic representation of every public source point. No nonidentity condition. -/
structure StatementRep (statement : Statement) (Pf Ps Pt C Df Ds Dt : RistrettoGroup) : Prop where
  pf : RistrettoRep statement.Pf Pf
  ps : RistrettoRep statement.Ps Ps
  pt : RistrettoRep statement.Pt Pt
  commitment : RistrettoRep statement.C C
  df : RistrettoRep statement.Df Df
  ds : RistrettoRep statement.Ds Ds
  dt : RistrettoRep statement.Dt Dt

/-- The actual source decoder returns a representative of the specified quotient value. -/
def DecodedPoint (bytes : Vector UInt8 32) (value : RistrettoGroup) : Prop :=
  ∃ point : RistrettoPoint, RistrettoPoint.decompress bytes = some point ∧ RistrettoRep point value

/-- Announcement decoding is a representation obligation, with no identity restrictions. -/
structure Decoded (proof : Proof) (Y0 Y1 Y2 Y3 : RistrettoGroup) : Prop where
  y0 : DecodedPoint proof.Y0 Y0
  y1 : DecodedPoint proof.Y1 Y1
  y2 : DecodedPoint proof.Y2 Y2
  y3 : DecodedPoint proof.Y3 Y3

/-- The primary challenge of the actual successful direct-verifier trace. -/
def directC (transcript : SigmaTranscript) (proof : Proof) (state : transcript.State) : ZMod L :=
  scalarToField (challenges transcript proof state).1

/-- The folding weight of the actual successful direct-verifier trace. -/
def directW (transcript : SigmaTranscript) (proof : Proof) (state : transcript.State) : ZMod L :=
  scalarToField (challenges transcript proof state).2.1

private theorem neg_value (scalar : Scalar.Value) :
    scalarToField (Scalar.neg scalar) = -scalarToField scalar := (scalar_neg_value scalar).2

attribute [local irreducible] Scalar.mul Scalar.neg scalarToField
  RistrettoPoint.vartimeMultiscalarMulN

/-- Every scalar actually passed to the source MSM is canonical whenever the stored responses
are canonical. The source multiplication and negation canonicalize arbitrary challenge bytes. -/
theorem msmScalars_wf (proof : Proof) (c w : Scalar.Value)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    ∀ j : Fin 13, (msmScalars proof c w)[j.val].WF := by
  intro j
  fin_cases j
  · exact zrValid
  · exact zxValid
  · exact scalar_neg_wf _
  · exact scalar_neg_wf _
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_neg_wf _
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_neg_wf _
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_neg_wf _

private theorem sum_thirteen {A : Type*} [AddCommMonoid A] (f : Fin 13 → A) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

set_option maxRecDepth 8192 in
/-- The direct thirteen-term Dalek computation represents the source folded residual. -/
theorem msm_rep (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (c w : Scalar.Value) (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (rawY0 rawY1 rawY2 rawY3 : RistrettoPoint)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (y0Rep : RistrettoRep rawY0 Y0) (y1Rep : RistrettoRep rawY1 Y1)
    (y2Rep : RistrettoRep rawY2 Y2) (y3Rep : RistrettoRep rawY3 Y3)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    RistrettoRep
      (RistrettoPoint.vartimeMultiscalarMulN (msmScalars proof c w)
        (msmPoints generators statement rawY0 rawY1 rawY2 rawY3))
      (foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
        (scalarToField c) (scalarToField w) (scalarToField proof.zr) (scalarToField proof.zx)) := by
  let values : Fin 13 → RistrettoGroup := ![H, G, C, Y0, Pf, Df, Y1, Ps, Ds, Y2, Pt, Dt, Y3]
  have pointsRep : ∀ j : Fin 13,
      RistrettoRep (msmPoints generators statement rawY0 rawY1 rawY2 rawY3)[j.val] (values j) := by
    intro j
    fin_cases j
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
    · exact statementRep.pt
    · exact statementRep.dt
    · exact y3Rep
  have result := ristretto_msm_repN (msmScalars proof c w)
    (msmPoints generators statement rawY0 rawY1 rawY2 rawY3) values pointsRep
    (msmScalars_wf proof c w zrValid zxValid)
  have scalarSum :
      (∑ j : Fin 13, scalarToField (msmScalars proof c w)[j.val] • values j) =
        foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
          (scalarToField c) (scalarToField w)
          (scalarToField proof.zr) (scalarToField proof.zx) := by
    rw [sum_thirteen]
    change scalarToField proof.zr • H + scalarToField proof.zx • G +
      scalarToField (Scalar.neg c) • C + scalarToField (Scalar.neg Scalar.ONE) • Y0 +
      scalarToField (Scalar.mul w proof.zr) • Pf +
      scalarToField (Scalar.mul (Scalar.neg w) c) • Df + scalarToField (Scalar.neg w) • Y1 +
      scalarToField (Scalar.mul (Scalar.mul w w) proof.zr) • Ps +
      scalarToField (Scalar.mul (Scalar.neg (Scalar.mul w w)) c) • Ds +
      scalarToField (Scalar.neg (Scalar.mul w w)) • Y2 +
      scalarToField (Scalar.mul (Scalar.mul w (Scalar.mul w w)) proof.zr) • Pt +
      scalarToField (Scalar.mul (Scalar.neg (Scalar.mul w (Scalar.mul w w))) c) • Dt +
      scalarToField (Scalar.neg (Scalar.mul w (Scalar.mul w w))) • Y3 = _
    simp only [scalar_mul_value, neg_value, scalar_one_value, foldedResidual]
  exact (congrArg (RistrettoRep
    (RistrettoPoint.vartimeMultiscalarMulN (msmScalars proof c w)
      (msmPoints generators statement rawY0 rawY1 rawY2 rawY3))) scalarSum).mp result

/-- Once all announcement bytes decode, the source final check is exactly the folded equation. -/
theorem finish_ok_iff_folded (generators : SigmaGenerators) (proof : Proof)
    (statement : Statement)
    (c w : Scalar.Value) (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (decoded : Decoded proof Y0 Y1 Y2 Y3)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    finish generators proof statement c w = .ok () ↔
      foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
        (scalarToField c) (scalarToField w)
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  obtain ⟨rawY0, d0, r0⟩ := decoded.y0
  obtain ⟨rawY1, d1, r1⟩ := decoded.y1
  obtain ⟨rawY2, d2, r2⟩ := decoded.y2
  obtain ⟨rawY3, d3, r3⟩ := decoded.y3
  have checkRep := msm_rep generators proof statement c w G H Pf Ps Pt C Df Ds Dt
    Y0 Y1 Y2 Y3 rawY0 rawY1 rawY2 rawY3 gRep hRep statementRep r0 r1 r2 r3 zrValid zxValid
  simp only [finish, d0, d1, d2, d3]
  change (if (RistrettoPoint.vartimeMultiscalarMulN (msmScalars proof c w)
    (msmPoints generators statement rawY0 rawY1 rawY2 rawY3)).isIdentity then
    Except.ok () else Except.error (⟨.AlgebraicRelation⟩ : ValidityProofVerificationError)) =
    .ok () ↔ _
  rw [show (if (RistrettoPoint.vartimeMultiscalarMulN (msmScalars proof c w)
      (msmPoints generators statement rawY0 rawY1 rawY2 rawY3)).isIdentity then
      Except.ok () else Except.error (⟨.AlgebraicRelation⟩ : ValidityProofVerificationError)) =
      .ok () ↔
      (RistrettoPoint.vartimeMultiscalarMulN (msmScalars proof c w)
        (msmPoints generators statement rawY0 rawY1 rawY2 rawY3)).isIdentity = true by simp]
  exact ristretto_is_identity_iff checkRep

/-- Exact direct acceptance: only the three source announcement guards and folded equation.
The combined commitment in a batched caller is therefore allowed to be zero. -/
theorem verifyDirect_ok_iff_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (decoded : Decoded proof Y0 Y1 Y2 Y3) (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    (verifyDirect transcript generators proof statement state).1 = .ok () ↔
      Sigma.isIdentityEncoding proof.Y0 = false ∧
      Sigma.isIdentityEncoding proof.Y1 = false ∧
      Sigma.isIdentityEncoding proof.Y2 = false ∧
      foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
        (directC transcript proof state) (directW transcript proof state)
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  rw [verifyDirect_ok_iff, finish_ok_iff_folded generators proof statement _ _
    G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 gRep hRep statementRep decoded zrValid zxValid]
  rfl

/-- Acceptance itself establishes successful decoding of all four announcement encodings. -/
theorem decoded_of_finish_ok (generators : SigmaGenerators) (proof : Proof)
    (statement : Statement) (c w : Scalar.Value)
    (accepted : finish generators proof statement c w = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, Decoded proof Y0 Y1 Y2 Y3 := by
  cases d0 : RistrettoPoint.decompress proof.Y0 with
  | none => simp [finish, d0] at accepted
  | some raw0 =>
    cases d1 : RistrettoPoint.decompress proof.Y1 with
    | none => simp [finish, d0, d1] at accepted
    | some raw1 =>
      cases d2 : RistrettoPoint.decompress proof.Y2 with
      | none => simp [finish, d0, d1, d2] at accepted
      | some raw2 =>
        cases d3 : RistrettoPoint.decompress proof.Y3 with
        | none => simp [finish, d0, d1, d2, d3] at accepted
        | some raw3 =>
          obtain ⟨Y0, r0⟩ := ristretto_decompress_rep proof.Y0 raw0 d0
          obtain ⟨Y1, r1⟩ := ristretto_decompress_rep proof.Y1 raw1 d1
          obtain ⟨Y2, r2⟩ := ristretto_decompress_rep proof.Y2 raw2 d2
          obtain ⟨Y3, r3⟩ := ristretto_decompress_rep proof.Y3 raw3 d3
          exact ⟨Y0, Y1, Y2, Y3, ⟨⟨raw0, d0, r0⟩, ⟨raw1, d1, r1⟩,
            ⟨raw2, d2, r2⟩, ⟨raw3, d3, r3⟩⟩⟩

/-- **A:** four accepting direct executions at a common primary challenge and distinct folding
weights establish the documented check. Successful decoding is derived from acceptance. -/
theorem verifyDirect_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 4 → transcript.State)
    (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (c : ZMod L)
    (sameChallenge : ∀ i, directC transcript proof (states i) = c)
    (distinctWeights : Function.Injective fun i => directW transcript proof (states i))
    (accepted : ∀ i, (verifyDirect transcript generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, Decoded proof Y0 Y1 Y2 Y3 ∧
      accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c
        (scalarToField proof.zr) (scalarToField proof.zx) := by
  obtain ⟨Y0, Y1, Y2, Y3, decoded⟩ := decoded_of_finish_ok generators proof statement _ _
    ((verifyDirect_ok_iff transcript generators proof statement (states 0)).mp (accepted 0)).2.2.2
  have residual (i : Fin 4) :
      foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c
        (directW transcript proof (states i)) (scalarToField proof.zr)
        (scalarToField proof.zx) = 0 := by
    have eqn := ((verifyDirect_ok_iff_folded transcript generators proof statement (states i)
      G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 gRep hRep statementRep decoded zrValid zxValid).mp
      (accepted i)).2.2.2
    simpa only [sameChallenge i] using eqn
  refine ⟨Y0, Y1, Y2, Y3, decoded, ?_⟩
  exact accepts_of_folded G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c _ _ _ _ _ _
    (distinctWeights.ne (by decide : (0 : Fin 4) ≠ 1))
    (distinctWeights.ne (by decide : (0 : Fin 4) ≠ 2))
    (distinctWeights.ne (by decide : (0 : Fin 4) ≠ 3))
    (distinctWeights.ne (by decide : (1 : Fin 4) ≠ 2))
    (distinctWeights.ne (by decide : (1 : Fin 4) ≠ 3))
    (distinctWeights.ne (by decide : (2 : Fin 4) ≠ 3))
    (residual 0) (residual 1) (residual 2) (residual 3)

/-- **B, internal verifier:** the documented check implies acceptance under exactly the
three source byte guards. No public key or commitment guard belongs to this source call. -/
theorem verifyDirect_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (decoded : Decoded proof Y0 Y1 Y2 Y3)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (guard0 : Sigma.isIdentityEncoding proof.Y0 = false)
    (guard1 : Sigma.isIdentityEncoding proof.Y1 = false)
    (guard2 : Sigma.isIdentityEncoding proof.Y2 = false)
    (checked : accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
      (directC transcript proof state) (scalarToField proof.zr) (scalarToField proof.zx)) :
    (verifyDirect transcript generators proof statement state).1 = .ok () := by
  apply (verifyDirect_ok_iff_folded transcript generators proof statement state
    G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 gRep hRep statementRep decoded zrValid zxValid).mpr
  exact ⟨guard0, guard1, guard2, accepts_imp_folded G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
    _ _ _ _ checked⟩

/-- Exact public acceptance adds precisely the three source public-point guards. -/
theorem verify_ok_iff_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (decoded : Decoded proof Y0 Y1 Y2 Y3)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ C ≠ 0 ∧
      Sigma.isIdentityEncoding proof.Y0 = false ∧
      Sigma.isIdentityEncoding proof.Y1 = false ∧
      Sigma.isIdentityEncoding proof.Y2 = false ∧
      foldedResidual G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
        (directC transcript proof (hashContext transcript statement state))
        (directW transcript proof (hashContext transcript statement state))
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  rw [verify_ok_iff, verifyDirect_ok_iff_folded transcript generators proof statement _
    G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 gRep hRep statementRep decoded zrValid zxValid]
  simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff statementRep.pf,
    ristretto_is_identity_iff statementRep.ps, ristretto_is_identity_iff statementRep.commitment]

/-- **B:** arbitrary proof data satisfying the documented check passes the public verifier
under its actual public and compressed-announcement guards. -/
theorem verify_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (decoded : Decoded proof Y0 Y1 Y2 Y3)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (pfNonzero : Pf ≠ 0) (psNonzero : Ps ≠ 0) (commitmentNonzero : C ≠ 0)
    (guard0 : Sigma.isIdentityEncoding proof.Y0 = false)
    (guard1 : Sigma.isIdentityEncoding proof.Y1 = false)
    (guard2 : Sigma.isIdentityEncoding proof.Y2 = false)
    (checked : accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
      (directC transcript proof (hashContext transcript statement state))
      (scalarToField proof.zr) (scalarToField proof.zx)) :
    (verify transcript generators proof statement state).1 = .ok () := by
  apply (verify_ok_iff_folded transcript generators proof statement state
    G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 gRep hRep statementRep decoded zrValid zxValid).mpr
  exact ⟨pfNonzero, psNonzero, commitmentNonzero, guard0, guard1, guard2,
    accepts_imp_folded G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 _ _ _ _ checked⟩

/-- **A:** four accepting public executions recover the documented equations. Public guards
and all decoder successes follow from the supplied executions rather than being assumed. -/
theorem verify_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 4 → transcript.State)
    (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (c : ZMod L)
    (sameChallenge : ∀ i,
      directC transcript proof (hashContext transcript statement (states i)) = c)
    (distinctWeights : Function.Injective fun i =>
      directW transcript proof (hashContext transcript statement (states i)))
    (accepted : ∀ i, (verify transcript generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, Decoded proof Y0 Y1 Y2 Y3 ∧
      accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c
        (scalarToField proof.zr) (scalarToField proof.zx) := by
  apply verifyDirect_pointA transcript generators proof statement
    (fun i => hashContext transcript statement (states i))
    G H Pf Ps Pt C Df Ds Dt gRep hRep statementRep zrValid zxValid c
    sameChallenge distinctWeights
  intro i
  exact ((verify_ok_iff transcript generators proof statement (states i)).mp (accepted i)).2.2.2

/-- Actual honest compression guarantees successful decoding without a nonzero premise. -/
theorem decodedPoint_of_encoded {bytes : Vector UInt8 32} {value : RistrettoGroup}
    (encoded : EncodedPoint bytes value) : DecodedPoint bytes value := by
  obtain ⟨raw, rep, rfl⟩ := encoded
  exact ristretto_decompress_compress rep

/-- **D, internal verifier:** honest formulas pass exactly when the three guarded honest
announcements are nonzero. This theorem quantifies over every nonce pair without a guard premise. -/
theorem honest_verifyDirect_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (x r yr yx : ZMod L)
    (witness : R G H Pf Ps Pt C Df Ds Dt x r)
    (encoded0 : EncodedPoint proof.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.Y2 (yr • Ps))
    (encoded3 : EncodedPoint proof.Y3 (yr • Pt))
    (responseR : scalarToField proof.zr = directC transcript proof state * r + yr)
    (responseX : scalarToField proof.zx = directC transcript proof state * x + yx) :
    (verifyDirect transcript generators proof statement state).1 = .ok () ↔
      yr • H + yx • G ≠ 0 ∧ yr • Pf ≠ 0 ∧ yr • Ps ≠ 0 := by
  have decoded : Decoded proof (yr • H + yx • G) (yr • Pf) (yr • Ps) (yr • Pt) :=
    ⟨decodedPoint_of_encoded encoded0, decodedPoint_of_encoded encoded1,
      decodedPoint_of_encoded encoded2, decodedPoint_of_encoded encoded3⟩
  rw [verifyDirect_ok_iff_folded transcript generators proof statement state
    G H Pf Ps Pt C Df Ds Dt _ _ _ _ gRep hRep statementRep decoded zrValid zxValid]
  have checked := completeness G H Pf Ps Pt C Df Ds Dt x r witness
    (directC transcript proof state) yr yx
  rw [← responseR, ← responseX] at checked
  rw [accepts_imp_folded G H Pf Ps Pt C Df Ds Dt _ _ _ _ _ _ _ _ checked]
  simp only [and_true, sigma_is_identity_encoding_false_of_encoded encoded0,
    sigma_is_identity_encoding_false_of_encoded encoded1,
    sigma_is_identity_encoding_false_of_encoded encoded2]

/-- **D:** exact public acceptance for honest data. Nonzero opening and value nonces are
not assumed; the necessary nonce and cancellation exclusions are conclusions of this equivalence. -/
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (x r yr yx : ZMod L)
    (witness : R G H Pf Ps Pt C Df Ds Dt x r)
    (encoded0 : EncodedPoint proof.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.Y2 (yr • Ps))
    (encoded3 : EncodedPoint proof.Y3 (yr • Pt))
    (responseR : scalarToField proof.zr =
      directC transcript proof (hashContext transcript statement state) * r + yr)
    (responseX : scalarToField proof.zx =
      directC transcript proof (hashContext transcript statement state) * x + yx) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ C ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0 := by
  rw [verify_ok_iff, honest_verifyDirect_iff transcript generators proof statement _
    G H Pf Ps Pt C Df Ds Dt gRep hRep statementRep zrValid zxValid x r yr yx witness
    encoded0 encoded1 encoded2 encoded3 responseR responseX]
  simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff statementRep.pf,
    ristretto_is_identity_iff statementRep.ps, ristretto_is_identity_iff statementRep.commitment,
    smul_eq_zero]
  tauto

/-- An honest zero opening nonce forces the first handle announcement to the identity.
The direct source verifier returns its transcript error, independently of every other input. -/
theorem honest_zero_nonce_direct_rejects (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (Pf : RistrettoGroup)
    (encoded : EncodedPoint proof.Y1 ((0 : ZMod L) • Pf)) :
    (verifyDirect transcript generators proof statement state).1 =
      .error ⟨.Transcript .ValidationError⟩ := by
  apply verifyDirect_reject_of_identity_announcement transcript generators proof statement state
  exact Or.inr (Or.inl ((sigma_is_identity_encoding_of_encoded encoded).mpr (zero_smul _ _)))

/-- **D, zero-nonce gap:** honestly encoding the zero opening nonce makes the unchanged
public Rust verifier reject. No nonidentity guard is assumed to rule out this case. -/
theorem honest_zero_nonce_rejects (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) (Pf : RistrettoGroup)
    (encoded : EncodedPoint proof.Y1 ((0 : ZMod L) • Pf)) :
    ∃ error, (verify transcript generators proof statement state).1 = .error error := by
  apply verify_reject_of_identity_announcement transcript generators proof statement state
  exact Or.inr (Or.inl ((sigma_is_identity_encoding_of_encoded encoded).mpr (zero_smul _ _)))

/-- **D, cancellation gap:** a cancelling honest commitment announcement is also rejected.
The condition is on the sum; individual nonzero nonce components do not suffice. -/
theorem honest_cancellation_rejects (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H : RistrettoGroup) (yr yx : ZMod L)
    (encoded : EncodedPoint proof.Y0 (yr • H + yx • G))
    (cancels : yr • H + yx • G = 0) :
    ∃ error, (verify transcript generators proof statement state).1 = .error error := by
  apply verify_reject_of_identity_announcement transcript generators proof statement state
  exact Or.inl ((sigma_is_identity_encoding_of_encoded encoded).mpr cancels)

end Solanalib.Math.SolanaZkSdk.GroupedValidity3
