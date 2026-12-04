import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.FieldSqrtComplete

/-!
# Direct Ristretto decoding from an inverse-root witness

The mathematical witness determines the coordinates independently of the sign of the
inverse root. Its equation proves that the direct root computation succeeds, and
the canonical coordinates prove the remaining source checks.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards curve25519_dalek.math

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

attribute [local irreducible] FieldElement51.mul FieldElement51.square
  FieldElement51.add FieldElement51.sub FieldElement51.negate FieldElement51.invsqrt
  FieldElement51.conditionalNegate FieldElement51.is_negative FieldElement51.is_zero fieldToField

/-- A valid inverse root and the recovered canonical coordinates force every source
step-two check to pass and determine its actual extended representation. -/
theorem ristretto_decompress_step2_of_inverse (s : FieldElement51) (hs : s.Bounded 51)
    (Q : Point Ed25519) (witness : CurveField)
    (inverse : witness^2 *
      ((-(d : CurveField) * (1 - (fieldToField s)^2)^2 - (1 + (fieldToField s)^2)^2) *
        (1 + (fieldToField s)^2)^2) = 1)
    (x_eq : Q.x = abs_edwards
      (2 * fieldToField s * (witness * (1 + (fieldToField s)^2))))
    (y_eq : Q.y = (1 - (fieldToField s)^2) *
      (witness * (witness * (1 + (fieldToField s)^2)) *
        (-(d : CurveField) * (1 - (fieldToField s)^2)^2 - (1 + (fieldToField s)^2)^2)))
    (negativeT : is_negative (Q.x * Q.y) = false) (nonzeroY : Q.y ≠ 0) :
    (RistrettoPoint.decompressStep2 s).1 = true ∧
      (RistrettoPoint.decompressStep2 s).2.1 = false ∧
      (RistrettoPoint.decompressStep2 s).2.2.1 = false ∧
      ExtendedRep (RistrettoPoint.decompressStep2 s).2.2.2.point Q := by
  let one := FieldElement51.ONE
  let ss := FieldElement51.square s
  have ssLaw := field51_square_value s (widen hs)
  let u1 := FieldElement51.sub one ss
  have u1Law := field51_sub_value one ss (widen field51_one.1) (widen ssLaw.1)
  let u2 := FieldElement51.add one ss
  have u2Bound := field51_add_bounded one ss (widen field51_one.1) ssLaw.1 (by decide)
  have u2Law := field51_add_value one ss (widen field51_one.1) (widen ssLaw.1)
  let u2sq := FieldElement51.square u2
  have u2sqLaw := field51_square_value u2 (widen u2Bound)
  let negD := FieldElement51.negate Constants.EDWARDS_D
  have negDLaw := field51_negate_value Constants.EDWARDS_D (widen field51_edwards_d.1)
  let u1sq := FieldElement51.square u1
  have u1sqLaw := field51_square_value u1 (widen u1Law.1)
  let product := FieldElement51.mul negD u1sq
  have productLaw := field51_mul_value negD u1sq (widen negDLaw.1) (widen u1sqLaw.1)
  let v := FieldElement51.sub product u2sq
  have vLaw := field51_sub_value product u2sq (widen productLaw.1) (widen u2sqLaw.1)
  let argument := FieldElement51.mul v u2sq
  have argumentLaw := field51_mul_value v u2sq (widen vLaw.1) (widen u2sqLaw.1)
  let root := FieldElement51.invsqrt argument
  let I := root.2
  have iBound : I.Bounded 52 := by
    simpa only [I, root, FieldElement51.invsqrt] using
      (field51_sqrt_ratio_i_value FieldElement51.ONE argument
        (widen field51_one.1) (widen argumentLaw.1)).1
  let Dx := FieldElement51.mul I u2
  have dxLaw := field51_mul_value I u2 (widen iBound) (widen u2Bound)
  let dxV := FieldElement51.mul Dx v
  have dxVLaw := field51_mul_value Dx v (widen dxLaw.1) (widen vLaw.1)
  let Dy := FieldElement51.mul I dxV
  have dyLaw := field51_mul_value I dxV (widen iBound) (widen dxVLaw.1)
  let twiceS := FieldElement51.add s s
  have twiceBound := field51_add_bounded s s hs hs (by decide)
  have twiceLaw := field51_add_value s s (widen hs) (widen hs)
  let xRaw := FieldElement51.mul twiceS Dx
  have xRawLaw := field51_mul_value twiceS Dx (widen twiceBound) (widen dxLaw.1)
  let x := FieldElement51.conditionalNegate xRaw (FieldElement51.is_negative xRaw)
  have xBound : x.Bounded 52 := field51_conditionalNegate_bounded xRaw xRawLaw.1 _
  let y := FieldElement51.mul u1 Dy
  have yLaw := field51_mul_value u1 Dy (widen u1Law.1) (widen dyLaw.1)
  let t := FieldElement51.mul x y
  have tLaw := field51_mul_value x y (widen xBound) (widen yLaw.1)
  have u1Value : fieldToField u1 = 1 - (fieldToField s)^2 := by
    rw [u1Law.2, field51_one.2, ssLaw.2]
  have u2Value : fieldToField u2 = 1 + (fieldToField s)^2 := by
    rw [u2Law, field51_one.2, ssLaw.2]
  have vValue : fieldToField v =
      -Ed25519.d * (fieldToField u1)^2 - (fieldToField u2)^2 := by
    rw [vLaw.2, productLaw.2, negDLaw.2, field51_edwards_d.2, u1sqLaw.2, u2sqLaw.2]
    rfl
  have vDirect : fieldToField v =
      -(d : CurveField) * (1 - (fieldToField s)^2)^2 - (1 + (fieldToField s)^2)^2 := by
    rw [vValue, u1Value, u2Value]
    rfl
  have argumentValue : fieldToField argument =
      (-(d : CurveField) * (1 - (fieldToField s)^2)^2 - (1 + (fieldToField s)^2)^2) *
        (1 + (fieldToField s)^2)^2 := by
    rw [argumentLaw.2, u2sqLaw.2, vDirect, u2Value]
  have witnessInverse : witness^2 * fieldToField argument = 1 := by
    rw [argumentValue]
    exact inverse
  have argumentNonzero : fieldToField argument ≠ 0 :=
    right_ne_zero_of_mul_eq_one witnessInverse
  have argumentSquare : IsSquare (fieldToField argument) := by
    refine ⟨witness⁻¹, ?_⟩
    have value : fieldToField argument = (witness^2)⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left witnessInverse, inv_inv]
    rw [value, ← inv_pow, sq]
  have accepted : root.1 = true :=
    field51_invsqrt_complete argument (widen argumentLaw.1) argumentNonzero argumentSquare
  have actualInverse := field51_invsqrt_success argument (widen argumentLaw.1) accepted
  change (fieldToField I)^2 * fieldToField argument = 1 at actualInverse
  have squares : (fieldToField I)^2 = witness^2 :=
    mul_right_cancel₀ argumentNonzero (actualInverse.trans witnessInverse.symm)
  have xValue : fieldToField x =
      abs_edwards (2 * fieldToField s * (fieldToField I * fieldToField u2)) := by
    rw [field51_abs_value xRaw (widen xRawLaw.1), xRawLaw.2, twiceLaw, dxLaw.2]
    congr 1
    ring
  have xQ : fieldToField x = Q.x := by
    rw [xValue, x_eq, u2Value]
    apply abs_edwards_eq_of_sq_eq
    simp only [mul_pow, squares]
  have yValue : fieldToField y =
      fieldToField u1 * (fieldToField I * (fieldToField I * fieldToField u2) *
        fieldToField v) := by
    rw [yLaw.2, dyLaw.2, dxVLaw.2, dxLaw.2]
    ring
  have yQ : fieldToField y = Q.y := by
    rw [yValue, y_eq, u1Value, u2Value, vDirect]
    linear_combination (1 - (fieldToField s)^2) * (1 + (fieldToField s)^2) *
      (-(d : CurveField) * (1 - (fieldToField s)^2)^2 -
        (1 + (fieldToField s)^2)^2) * squares
  change root.1 = true ∧ FieldElement51.is_negative t = false ∧
    FieldElement51.is_zero y = false ∧ ExtendedRep ⟨x, y, one, t⟩ Q
  refine ⟨accepted, ?_, ?_, ?_⟩
  · rw [field51_is_negative_value t (widen tLaw.1), tLaw.2, xQ, yQ]
    exact negativeT
  · apply Bool.eq_false_iff.mpr
    intro zero
    exact nonzeroY (yQ.symm.trans ((field51_is_zero_value y (widen yLaw.1)).mp zero))
  · refine ⟨⟨widen xBound, widen yLaw.1, widen field51_one.1, widen tLaw.1⟩, ?_, ?_, ?_, ?_⟩
    · exact field51_one.2 ▸ one_ne_zero
    · simpa only [one, field51_one.2, mul_one] using xQ
    · simpa only [one, field51_one.2, mul_one] using yQ
    · simp only [one, field51_one.2, mul_one, t, tLaw.2, xQ, yQ]

end Solanalib.Math.Curve25519Dalek
