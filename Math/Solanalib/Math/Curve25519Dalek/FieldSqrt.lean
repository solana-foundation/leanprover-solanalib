import Solanalib.Math.Curve25519Dalek.FieldPowers

/-!
# Direct ratio square roots

The source candidate, field comparisons, sign correction and final absolute value are
connected to the certified field. The successful-result theorem is the operation property
used by Ristretto decoding; its proof follows the existing Dalek square-root check argument.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek
open curve25519_dalek.math

set_option exponentiation.threshold 255

/-- The field expression computed by the source square-root candidate chain. -/
def sqrtRatioCandidate (u v : Edwards.CurveField) : Edwards.CurveField :=
  let v3 := v^2 * v
  let v7 := v3^2 * v
  (u * v3) * (u * v7)^(2^252 - 3)

/-- The source three field checks and two sign corrections, interpreted in the field. -/
def sqrtRatioCorrection (u v r : Edwards.CurveField) : Bool × Edwards.CurveField :=
  let check := v * r^2
  let correct := decide (check = u)
  let flipped := decide (check = -u)
  let flippedI := decide (check = -u * sqrt_m1)
  (correct || flipped, abs_edwards (if flipped || flippedI then sqrt_m1 * r else r))

private theorem sqrt_m1_ne_neg_one : (sqrt_m1 : Edwards.CurveField) ≠ -1 := by
  intro equal
  have square := sqrt_m1_sq
  rw [equal] at square
  norm_num only [neg_sq, one_pow] at square
  exact (by decide : (1 : Edwards.CurveField) ≠ -1) square

/-- Success of the actual source sign checks certifies the square-root equation. -/
theorem sqrtRatioCorrection_success (u v r : Edwards.CurveField)
    (accepted : (sqrtRatioCorrection u v r).1 = true) :
    (sqrtRatioCorrection u v r).2^2 * v = u := by
  by_cases flipped : v * r^2 = -u
  · simp only [sqrtRatioCorrection, flipped, decide_true, Bool.true_or, Bool.or_true,
      ite_true, abs_edwards_sq, mul_pow, sqrt_m1_sq]
    linear_combination -flipped
  · have correct : v * r^2 = u := by
      simpa only [sqrtRatioCorrection, flipped, decide_false, Bool.or_false,
        decide_eq_true_eq] using accepted
    by_cases flippedI : v * r^2 = -u * sqrt_m1
    · have zero : u = 0 := by
        have product : u * (1 + sqrt_m1) = 0 := by
          linear_combination flippedI - correct
        rcases mul_eq_zero.mp product with zero | impossible
        · exact zero
        · exact False.elim (sqrt_m1_ne_neg_one (by linear_combination impossible))
      exact False.elim (flipped (by rw [correct, zero, neg_zero]))
    · simp only [sqrtRatioCorrection, flipped, flippedI, decide_false, Bool.false_or,
        Bool.false_eq_true, ite_false, abs_edwards_sq]
      linear_combination correct

/-- Both result branches choose the nonnegative root representative. -/
theorem sqrtRatioCorrection_nonnegative (u v r : Edwards.CurveField) :
    is_negative (sqrtRatioCorrection u v r).2 = false :=
  is_negative_abs_edwards _

private theorem bound54 {a : FieldElement51} (ha : a.Bounded 52) : a.Bounded 54 :=
  field51_bounded_mono ha (by decide)

private theorem bound64 {a : FieldElement51} {bits : Nat} (ha : a.Bounded bits)
    (width : bits ≤ 64 := by decide) : a.Bounded 64 := field51_bounded_mono ha width

attribute [local irreducible] FieldElement51.square FieldElement51.mul
  FieldElement51.pow_p58 FieldElement51.negate FieldElement51.ct_eq FieldElement51.is_negative
  sqrtRatioCandidate fieldToField

/-- Every direct source operation in ratio square root agrees with its field interpretation;
this also proves the 52-bit output bound on both result branches. -/
theorem field51_sqrt_ratio_i_value (u v : FieldElement51)
    (hu : u.Bounded 54) (hv : v.Bounded 54) :
    (FieldElement51.sqrt_ratio_i u v).2.Bounded 52 ∧
      (FieldElement51.sqrt_ratio_i u v).1 =
        (sqrtRatioCorrection (fieldToField u) (fieldToField v)
          (sqrtRatioCandidate (fieldToField u) (fieldToField v))).1 ∧
      fieldToField (FieldElement51.sqrt_ratio_i u v).2 =
        (sqrtRatioCorrection (fieldToField u) (fieldToField v)
          (sqrtRatioCandidate (fieldToField u) (fieldToField v))).2 := by
  let v2 := FieldElement51.square v
  have v2Law : v2.Bounded 52 ∧ fieldToField v2 = (fieldToField v)^2 :=
    field51_square_value v hv
  let v3 := FieldElement51.mul v2 v
  have v3Law : v3.Bounded 52 ∧ fieldToField v3 = fieldToField v2 * fieldToField v :=
    field51_mul_value v2 v (bound54 v2Law.1) hv
  let v6 := FieldElement51.square v3
  have v6Law : v6.Bounded 52 ∧ fieldToField v6 = (fieldToField v3)^2 :=
    field51_square_value v3 (bound54 v3Law.1)
  let v7 := FieldElement51.mul v6 v
  have v7Law : v7.Bounded 52 ∧ fieldToField v7 = fieldToField v6 * fieldToField v :=
    field51_mul_value v6 v (bound54 v6Law.1) hv
  let uv3 := FieldElement51.mul u v3
  have uv3Law : uv3.Bounded 52 ∧ fieldToField uv3 = fieldToField u * fieldToField v3 :=
    field51_mul_value u v3 hu (bound54 v3Law.1)
  let uv7 := FieldElement51.mul u v7
  have uv7Law : uv7.Bounded 52 ∧ fieldToField uv7 = fieldToField u * fieldToField v7 :=
    field51_mul_value u v7 hu (bound54 v7Law.1)
  let powered := FieldElement51.pow_p58 uv7
  have poweredLaw : powered.Bounded 52 ∧ fieldToField powered = (fieldToField uv7)^(2^252 - 3) :=
    field51_pow_p58_value uv7 (bound54 uv7Law.1)
  let r := FieldElement51.mul uv3 powered
  have rLaw : r.Bounded 52 ∧ fieldToField r = fieldToField uv3 * fieldToField powered :=
    field51_mul_value uv3 powered (bound54 uv3Law.1) (bound54 poweredLaw.1)
  let r2 := FieldElement51.square r
  have r2Law : r2.Bounded 52 ∧ fieldToField r2 = (fieldToField r)^2 :=
    field51_square_value r (bound54 rLaw.1)
  let check := FieldElement51.mul v r2
  have checkLaw : check.Bounded 52 ∧ fieldToField check = fieldToField v * fieldToField r2 :=
    field51_mul_value v r2 hv (bound54 r2Law.1)
  let negU := FieldElement51.negate u
  have negULaw : negU.Bounded 52 ∧ fieldToField negU = -fieldToField u :=
    field51_negate_value u hu
  let negUI := FieldElement51.mul negU Constants.SQRT_M1
  have negUILaw : negUI.Bounded 52 ∧
      fieldToField negUI = fieldToField negU * fieldToField Constants.SQRT_M1 :=
    field51_mul_value negU Constants.SQRT_M1 (bound54 negULaw.1)
      (field51_bounded_mono field51_sqrt_m1.1 (by decide))
  let rPrime := FieldElement51.mul Constants.SQRT_M1 r
  have rPrimeLaw : rPrime.Bounded 52 ∧
      fieldToField rPrime = fieldToField Constants.SQRT_M1 * fieldToField r :=
    field51_mul_value Constants.SQRT_M1 r
      (field51_bounded_mono field51_sqrt_m1.1 (by decide)) (bound54 rLaw.1)
  let correct := FieldElement51.ct_eq check u
  let flipped := FieldElement51.ct_eq check negU
  let flippedI := FieldElement51.ct_eq check negUI
  let selected := FieldElement51.conditionalSelect r rPrime (flipped || flippedI)
  have selectedBound : selected.Bounded 52 :=
    field51_select_bounded r rPrime _ rLaw.1 rPrimeLaw.1
  let result := FieldElement51.conditionalNegate selected (FieldElement51.is_negative selected)
  change result.Bounded 52 ∧ (correct || flipped) = _ ∧ fieldToField result = _
  have candidate : fieldToField r = sqrtRatioCandidate (fieldToField u) (fieldToField v) := by
    rw [rLaw.2, uv3Law.2, poweredLaw.2, uv7Law.2, v7Law.2, v6Law.2, v3Law.2, v2Law.2]
    unfold sqrtRatioCandidate
    rfl
  have checkValue : fieldToField check = fieldToField v *
      (sqrtRatioCandidate (fieldToField u) (fieldToField v))^2 := by
    rw [checkLaw.2, r2Law.2, candidate]
  have correctValue : correct = decide (fieldToField v *
      (sqrtRatioCandidate (fieldToField u) (fieldToField v))^2 = fieldToField u) := by
    dsimp only [correct]
    rw [field51_ct_eq_decide check u (bound64 checkLaw.1) (bound64 hu), checkValue]
  have flippedValue : flipped = decide (fieldToField v *
      (sqrtRatioCandidate (fieldToField u) (fieldToField v))^2 = -fieldToField u) := by
    dsimp only [flipped]
    rw [field51_ct_eq_decide check negU (bound64 checkLaw.1) (bound64 negULaw.1),
      checkValue, negULaw.2]
  have flippedIValue : flippedI = decide (fieldToField v *
      (sqrtRatioCandidate (fieldToField u) (fieldToField v))^2 =
        -fieldToField u * sqrt_m1) := by
    dsimp only [flippedI]
    rw [field51_ct_eq_decide check negUI (bound64 checkLaw.1) (bound64 negUILaw.1),
      checkValue, negUILaw.2, negULaw.2, field51_sqrt_m1.2]
  refine ⟨field51_conditionalNegate_bounded selected selectedBound _, ?_, ?_⟩
  · unfold sqrtRatioCorrection
    rw [correctValue, flippedValue]
  · change fieldToField (FieldElement51.conditionalNegate selected
      (FieldElement51.is_negative selected)) = _
    rw [field51_abs_value selected (bound54 selectedBound)]
    change abs_edwards (fieldToField (FieldElement51.conditionalSelect r rPrime _)) = _
    unfold sqrtRatioCorrection
    rw [field51_select_value, rPrimeLaw.2, field51_sqrt_m1.2, candidate,
      flippedValue, flippedIValue]

attribute [local irreducible] FieldElement51.sqrt_ratio_i

/-- An accepted direct ratio square root satisfies the actual field equation. -/
theorem field51_sqrt_ratio_i_success (u v : FieldElement51)
    (hu : u.Bounded 54) (hv : v.Bounded 54)
    (accepted : (FieldElement51.sqrt_ratio_i u v).1 = true) :
    (fieldToField (FieldElement51.sqrt_ratio_i u v).2)^2 * fieldToField v = fieldToField u := by
  have law := field51_sqrt_ratio_i_value u v hu hv
  rw [law.2.1] at accepted
  rw [law.2.2]
  exact sqrtRatioCorrection_success _ _ _ accepted

/-- The direct result is nonnegative on both source branches. -/
theorem field51_sqrt_ratio_i_nonnegative (u v : FieldElement51)
    (hu : u.Bounded 54) (hv : v.Bounded 54) :
    is_negative (fieldToField (FieldElement51.sqrt_ratio_i u v).2) = false := by
  rw [(field51_sqrt_ratio_i_value u v hu hv).2.2]
  exact sqrtRatioCorrection_nonnegative _ _ _

/-- Success of the direct inverse-square-root wrapper certifies an inverse square root. -/
theorem field51_invsqrt_success (v : FieldElement51) (hv : v.Bounded 54)
    (accepted : (FieldElement51.invsqrt v).1 = true) :
    (fieldToField (FieldElement51.invsqrt v).2)^2 * fieldToField v = 1 := by
  have law := field51_sqrt_ratio_i_success FieldElement51.ONE v
    (field51_bounded_mono field51_one.1 (by decide)) hv accepted
  simpa only [FieldElement51.invsqrt, field51_one.2] using law

end Solanalib.Math.Curve25519Dalek
