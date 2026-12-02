import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.RistrettoMsm
import Solanalib.Math.Curve25519Dalek.ScalarOperations
import Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality
import Solanalib.Math.SolanaZkSdk.Vandermonde
import Solanalib.Specs.SolanaZkSdk.CiphertextCiphertextEquality

/-!
# Ciphertext–ciphertext equality: the direct verifier equations

The source fourteen-term Dalek call computes a cubic polynomial in the folding weight.
One accepting execution supplies successful decoding, the implemented guards and a zero
evaluation. Four distinct weights at one primary challenge recover the four documented
equations.
The protocol algebra reuses the existing ciphertext-equality mathematics.
Scalar, point and decoding laws are proved for the direct functional operations.
-/

namespace Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek
open CiphertextCiphertextEqualityProof

attribute [local irreducible] Scalar.mul Scalar.neg

/-- Mathematical values of the supplied generators, public keys and ciphertext points. -/
structure Parameters where
  G : Edwards.RistrettoGroup
  H : Edwards.RistrettoGroup
  Pf : Edwards.RistrettoGroup
  Ps : Edwards.RistrettoGroup
  Cf : Edwards.RistrettoGroup
  Df : Edwards.RistrettoGroup
  Cs : Edwards.RistrettoGroup
  Ds : Edwards.RistrettoGroup

/-- Representation facts only; every field may represent the identity. -/
structure Represented (parameters : Parameters) (generators : SigmaGenerators)
    (input : Input) : Prop where
  G : RistrettoRep generators.G parameters.G
  H : RistrettoRep generators.H parameters.H
  Pf : RistrettoRep input.firstPubkey parameters.Pf
  Ps : RistrettoRep input.secondPubkey parameters.Ps
  Cf : RistrettoRep input.firstCommitment parameters.Cf
  Df : RistrettoRep input.firstHandle parameters.Df
  Cs : RistrettoRep input.secondCommitment parameters.Cs
  Ds : RistrettoRep input.secondHandle parameters.Ds

/-- The original witness relation contains no verifier guard or nonce restriction. -/
def Witness (parameters : Parameters) (s x r : ZMod L) : Prop :=
  R parameters.G parameters.H parameters.Pf parameters.Df parameters.Ps parameters.Cf
    parameters.Cs parameters.Ds s x r

/-- Exactly the four equations documented by the original protocol. -/
def Documented (parameters : Parameters) (Y0 Y1 Y2 Y3 : Edwards.RistrettoGroup)
    (c zs zx zr : ZMod L) : Prop :=
  accepts parameters.G parameters.H parameters.Pf parameters.Df parameters.Ps parameters.Cf
    parameters.Cs parameters.Ds Y0 Y1 Y2 Y3 c zs zx zr

/-- The source MSM regrouped into four residuals with their actual folding coefficients. -/
def folded (parameters : Parameters) (Y0 Y1 Y2 Y3 : Edwards.RistrettoGroup)
    (c w zs zx zr : ZMod L) : Edwards.RistrettoGroup :=
  (zs • parameters.Pf - c • parameters.H - Y0) +
    w • (zx • parameters.G + zs • parameters.Df - c • parameters.Cf - Y1) +
    (w * w) • (zx • parameters.G + zr • parameters.H - c • parameters.Cs - Y2) +
    (w * w * w) • (zr • parameters.Ps - c • parameters.Ds - Y3)

/-- Every documented equation implies the folded check at every weight, including zero. -/
theorem documented_folded (parameters : Parameters) (Y0 Y1 Y2 Y3 : Edwards.RistrettoGroup)
    (c w zs zx zr : ZMod L) (equations : Documented parameters Y0 Y1 Y2 Y3 c zs zx zr) :
    folded parameters Y0 Y1 Y2 Y3 c w zs zx zr = 0 := by
  rcases equations with ⟨h0, h1, h2, h3⟩
  simp [folded, h0, h1, h2, h3]

/-- Four distinct weights suffice to recover the equations; no weight must be nonzero. -/
theorem documented_of_folded (parameters : Parameters) (Y0 Y1 Y2 Y3 : Edwards.RistrettoGroup)
    (c w1 w2 w3 w4 zs zx zr : ZMod L)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4)
    (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (e1 : folded parameters Y0 Y1 Y2 Y3 c w1 zs zx zr = 0)
    (e2 : folded parameters Y0 Y1 Y2 Y3 c w2 zs zx zr = 0)
    (e3 : folded parameters Y0 Y1 Y2 Y3 c w3 zs zx zr = 0)
    (e4 : folded parameters Y0 Y1 Y2 Y3 c w4 zs zx zr = 0) :
    Documented parameters Y0 Y1 Y2 Y3 c zs zx zr := by
  obtain ⟨r0, r1, r2, r3⟩ := vandermonde4 h12 h13 h14 h23 h24 h34 e1 e2 e3 e4
  exact ⟨(sub_eq_zero.mp r0).symm, (sub_eq_zero.mp r1).symm,
    (sub_eq_zero.mp r2).symm, (sub_eq_zero.mp r3).symm⟩

/-- **D, algebraic part:** all three nonces range over the entire scalar field. -/
theorem algebraic_completeness (parameters : Parameters) (s x r : ZMod L)
    (witness : Witness parameters s x r) (c ys yx yr : ZMod L) :
    Documented parameters (ys • parameters.Pf) (yx • parameters.G + ys • parameters.Df)
      (yx • parameters.G + yr • parameters.H) (yr • parameters.Ps)
      c (c * s + ys) (c * x + yx) (c * r + yr) :=
  completeness parameters.G parameters.H parameters.Pf parameters.Df parameters.Ps
    parameters.Cf parameters.Cs parameters.Ds s x r witness c ys yx yr

/-- The primary challenge of the total honest transcript prefix. -/
def challenge (transcript : SigmaTranscript) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) : ZMod L :=
  scalarToField (trace transcript proof input state).1

/-- The folding weight of the total transcript prefix. -/
def weight (transcript : SigmaTranscript) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) : ZMod L :=
  scalarToField (trace transcript proof input state).2.1

/-- The direct source operations represent the exact cubic residual polynomial.
Only `zs` requires canonical bytes: all other responses enter reducing multiplication. -/
theorem check_rep (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (parameters : Parameters)
    (represented : Represented parameters generators input)
    (Y0 Y1 Y2 Y3 : RistrettoPoint) (y0 y1 y2 y3 : Edwards.RistrettoGroup)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1)
    (rep2 : RistrettoRep Y2 y2) (rep3 : RistrettoRep Y3 y3)
    (zsValid : proof.zs.WF) (c w : Scalar.Value) :
    RistrettoRep (check generators proof input Y0 Y1 Y2 Y3 c w)
      (folded parameters y0 y1 y2 y3 (scalarToField c) (scalarToField w)
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)) := by
  let points : Vector Edwards.RistrettoGroup 14 :=
    #v[parameters.Pf, parameters.H, y0, parameters.G, parameters.Df, parameters.Cf,
      y1, parameters.G, parameters.H, parameters.Cs, y2, parameters.Ps, parameters.Ds, y3]
  have hp : ∀ j : Fin 14, RistrettoRep (msmPoints generators input Y0 Y1 Y2 Y3)[j.val]
      points[j.val] := by
    intro j
    fin_cases j <;>
      first | exact represented.Pf | exact represented.Ps | exact represented.H |
        exact represented.G | exact represented.Cf | exact represented.Df |
        exact represented.Cs | exact represented.Ds | exact rep0 | exact rep1 |
        exact rep2 | exact rep3
  have hs : ∀ j : Fin 14, (msmScalars proof c w)[j.val].WF := by
    intro j
    fin_cases j
    · exact zsValid
    · exact scalar_neg_wf c
    · exact scalar_neg_wf Scalar.ONE
    · exact scalar_mul_wf w proof.zx
    · exact scalar_mul_wf w proof.zs
    · exact scalar_mul_wf (Scalar.neg w) c
    · exact scalar_neg_wf w
    · exact scalar_mul_wf (Scalar.mul w w) proof.zx
    · exact scalar_mul_wf (Scalar.mul w w) proof.zr
    · exact scalar_mul_wf (Scalar.neg (Scalar.mul w w)) c
    · exact scalar_neg_wf (Scalar.mul w w)
    · exact scalar_mul_wf (Scalar.mul w (Scalar.mul w w)) proof.zr
    · exact scalar_mul_wf (Scalar.neg (Scalar.mul w (Scalar.mul w w))) c
    · exact scalar_neg_wf (Scalar.mul w (Scalar.mul w w))
  have h := ristretto_msm_repN (msmScalars proof c w)
    (msmPoints generators input Y0 Y1 Y2 Y3) (fun j => points[j.val]) hp hs
  have value : (∑ j : Fin 14, scalarToField (msmScalars proof c w)[j.val] • points[j.val]) =
      folded parameters y0 y1 y2 y3 (scalarToField c) (scalarToField w)
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change scalarToField proof.zs • parameters.Pf +
      (scalarToField (Scalar.neg c) • parameters.H +
      (scalarToField (Scalar.neg Scalar.ONE) • y0 +
      (scalarToField (Scalar.mul w proof.zx) • parameters.G +
      (scalarToField (Scalar.mul w proof.zs) • parameters.Df +
      (scalarToField (Scalar.mul (Scalar.neg w) c) • parameters.Cf +
      (scalarToField (Scalar.neg w) • y1 +
      (scalarToField (Scalar.mul (Scalar.mul w w) proof.zx) • parameters.G +
      (scalarToField (Scalar.mul (Scalar.mul w w) proof.zr) • parameters.H +
      (scalarToField (Scalar.mul (Scalar.neg (Scalar.mul w w)) c) • parameters.Cs +
      (scalarToField (Scalar.neg (Scalar.mul w w)) • y2 +
      (scalarToField (Scalar.mul (Scalar.mul w (Scalar.mul w w)) proof.zr) • parameters.Ps +
      (scalarToField (Scalar.mul (Scalar.neg (Scalar.mul w (Scalar.mul w w))) c) • parameters.Ds +
      (scalarToField (Scalar.neg (Scalar.mul w (Scalar.mul w w))) • y3 + 0))))))))))))) = _
    have negValue (a : Scalar.Value) := (scalar_neg_value a).2
    simp only [scalar_mul_value, negValue, scalar_one_value, folded]
    module
  rw [value] at h
  exact h

/-- Given successful decodes, acceptance means exactly the guards and the folded equation. -/
theorem verify_ok_iff_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (Y0 Y1 Y2 Y3 : RistrettoPoint) (y0 y1 y2 y3 : Edwards.RistrettoGroup)
    (decode0 : RistrettoPoint.decompress proof.Y0 = some Y0)
    (decode1 : RistrettoPoint.decompress proof.Y1 = some Y1)
    (decode2 : RistrettoPoint.decompress proof.Y2 = some Y2)
    (decode3 : RistrettoPoint.decompress proof.Y3 = some Y3)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1)
    (rep2 : RistrettoRep Y2 y2) (rep3 : RistrettoRep Y3 y3)
    (zsValid : proof.zs.WF) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      Guards proof input ∧ folded parameters y0 y1 y2 y3 (challenge transcript proof input state)
        (weight transcript proof input state) (scalarToField proof.zs)
        (scalarToField proof.zx) (scalarToField proof.zr) = 0 := by
  rw [verify_ok_iff]
  simp only [decode0, decode1, decode2, decode3, Option.some.injEq, exists_and_left,
    exists_eq_left']
  exact and_congr_right fun _ => ristretto_is_identity_iff
    (check_rep generators proof input parameters represented Y0 Y1 Y2 Y3 y0 y1 y2 y3
      rep0 rep1 rep2 rep3 zsValid _ _)

/-- **A, one execution:** acceptance supplies every decode, valid point and folded equation.
No announcement validity, witness, nonce or nonidentity condition is assumed. -/
theorem verify_direct_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (zsValid : proof.zs.WF)
    (accepted : (verifyDirect transcript generators proof input state).1 = .ok ()) :
    Guards proof input ∧ ∃ Y0 Y1 Y2 Y3 y0 y1 y2 y3,
      RistrettoPoint.decompress proof.Y0 = some Y0 ∧
      RistrettoPoint.decompress proof.Y1 = some Y1 ∧
      RistrettoPoint.decompress proof.Y2 = some Y2 ∧
      RistrettoPoint.decompress proof.Y3 = some Y3 ∧
      RistrettoRep Y0 y0 ∧ RistrettoRep Y1 y1 ∧ RistrettoRep Y2 y2 ∧ RistrettoRep Y3 y3 ∧
      folded parameters y0 y1 y2 y3 (challenge transcript proof input state)
        (weight transcript proof input state) (scalarToField proof.zs)
        (scalarToField proof.zx) (scalarToField proof.zr) = 0 := by
  obtain ⟨guards, Y0, Y1, Y2, Y3, h0, h1, h2, h3, checked⟩ :=
    (verify_ok_iff transcript generators proof input state).mp accepted
  obtain ⟨y0, rep0⟩ := ristretto_decompress_rep proof.Y0 Y0 h0
  obtain ⟨y1, rep1⟩ := ristretto_decompress_rep proof.Y1 Y1 h1
  obtain ⟨y2, rep2⟩ := ristretto_decompress_rep proof.Y2 Y2 h2
  obtain ⟨y3, rep3⟩ := ristretto_decompress_rep proof.Y3 Y3 h3
  refine ⟨guards, Y0, Y1, Y2, Y3, y0, y1, y2, y3,
    h0, h1, h2, h3, rep0, rep1, rep2, rep3, ?_⟩
  exact (ristretto_is_identity_iff
    (check_rep generators proof input parameters represented Y0 Y1 Y2 Y3 y0 y1 y2 y3
      rep0 rep1 rep2 rep3 zsValid _ _)).mp checked

/-- **B:** documented equations imply direct acceptance under exactly the source guards.
Representation facts are separate. Challenges and responses may be zero. -/
theorem verify_direct_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (Y0 Y1 Y2 Y3 : RistrettoPoint) (y0 y1 y2 y3 : Edwards.RistrettoGroup)
    (decode0 : RistrettoPoint.decompress proof.Y0 = some Y0)
    (decode1 : RistrettoPoint.decompress proof.Y1 = some Y1)
    (decode2 : RistrettoPoint.decompress proof.Y2 = some Y2)
    (decode3 : RistrettoPoint.decompress proof.Y3 = some Y3)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1)
    (rep2 : RistrettoRep Y2 y2) (rep3 : RistrettoRep Y3 y3)
    (zsValid : proof.zs.WF) (guards : Guards proof input)
    (equations : Documented parameters y0 y1 y2 y3 (challenge transcript proof input state)
      (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)) :
    (verifyDirect transcript generators proof input state).1 = .ok () := by
  apply (verify_ok_iff_folded transcript generators proof input state parameters represented
    Y0 Y1 Y2 Y3 y0 y1 y2 y3 decode0 decode1 decode2 decode3 rep0 rep1 rep2 rep3 zsValid).mpr
  exact ⟨guards, documented_folded parameters y0 y1 y2 y3 _ _ _ _ _ equations⟩

/-- **A, documented check:** four accepting executions at a common primary challenge and
distinct weights imply all four equations. Decoding is recovered from the first execution. -/
theorem verify_direct_pointA_four (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input)
    (states : Fin 4 → transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (accepted : ∀ i, (verifyDirect transcript generators proof input (states i)).1 = .ok ())
    (common : ∀ i, challenge transcript proof input (states i) =
      challenge transcript proof input (states 0))
    (distinct : Function.Injective fun i => weight transcript proof input (states i)) :
    Guards proof input ∧ ∃ Y0 Y1 Y2 Y3 y0 y1 y2 y3,
      RistrettoPoint.decompress proof.Y0 = some Y0 ∧
      RistrettoPoint.decompress proof.Y1 = some Y1 ∧
      RistrettoPoint.decompress proof.Y2 = some Y2 ∧
      RistrettoPoint.decompress proof.Y3 = some Y3 ∧
      RistrettoRep Y0 y0 ∧ RistrettoRep Y1 y1 ∧ RistrettoRep Y2 y2 ∧ RistrettoRep Y3 y3 ∧
      Documented parameters y0 y1 y2 y3 (challenge transcript proof input (states 0))
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr) := by
  obtain ⟨guards, Y0, Y1, Y2, Y3, y0, y1, y2, y3, d0, d1, d2, d3,
    r0, r1, r2, r3, _⟩ := verify_direct_pointA transcript generators proof input (states 0)
      parameters represented zsValid (accepted 0)
  have evaluations (i : Fin 4) :=
    ((verify_ok_iff_folded transcript generators proof input (states i) parameters represented
      Y0 Y1 Y2 Y3 y0 y1 y2 y3 d0 d1 d2 d3 r0 r1 r2 r3 zsValid).mp (accepted i)).2
  have fixed (i : Fin 4) :
      folded parameters y0 y1 y2 y3 (challenge transcript proof input (states 0))
        (weight transcript proof input (states i)) (scalarToField proof.zs)
        (scalarToField proof.zx) (scalarToField proof.zr) = 0 := by
    simpa only [common i] using evaluations i
  refine ⟨guards, Y0, Y1, Y2, Y3, y0, y1, y2, y3, d0, d1, d2, d3,
    r0, r1, r2, r3, ?_⟩
  exact documented_of_folded parameters y0 y1 y2 y3 _ _ _ _ _ _ _ _
    (distinct.ne (by decide : (0 : Fin 4) ≠ 1))
    (distinct.ne (by decide : (0 : Fin 4) ≠ 2))
    (distinct.ne (by decide : (0 : Fin 4) ≠ 3))
    (distinct.ne (by decide : (1 : Fin 4) ≠ 2))
    (distinct.ne (by decide : (1 : Fin 4) ≠ 3))
    (distinct.ne (by decide : (2 : Fin 4) ≠ 3))
    (fixed 0) (fixed 1) (fixed 2) (fixed 3)

end Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality
