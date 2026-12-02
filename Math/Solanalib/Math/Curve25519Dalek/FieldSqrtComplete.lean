import Solanalib.Math.Curve25519Dalek.FieldSqrt

/-!
# Completeness of the direct inverse square root

The existing square-root argument is specialized to numerator one in the certified field.
Euler's criterion proves that the actual source comparison accepts every nonzero square.
The zero-input theorem separately records the returned zero root, without excluding that
case from callers of the direct implementation.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek
open curve25519_dalek.math

set_option exponentiation.threshold 255

private theorem invsqrt_check_square (v : Edwards.CurveField) (nonzero : v ≠ 0)
    (square : IsSquare v) : (v * (sqrtRatioCandidate 1 v)^2)^2 = 1 := by
  have euler : v^(p / 2) = 1 := (ZMod.euler_criterion p nonzero).mp square
  have collect (e : Nat) :
      (v * (v^2 * v * ((v^2 * v)^2 * v)^e)^2)^2 = v^(28 * e + 14) := by
    ring
  have exponent : 28 * (2^252 - 3) + 14 = (p / 2) * 7 := by
    norm_num [p]
  simp only [sqrtRatioCandidate, one_mul, collect, exponent, pow_mul, euler, one_pow]

/-- The source inverse-square-root sign checks accept every nonzero square. -/
theorem field51_invsqrt_complete (v : FieldElement51) (hv : v.Bounded 54)
    (nonzero : fieldToField v ≠ 0) (square : IsSquare (fieldToField v)) :
    (FieldElement51.invsqrt v).1 = true := by
  have law := field51_sqrt_ratio_i_value FieldElement51.ONE v
    (field51_bounded_mono field51_one.1 (by decide)) hv
  change (FieldElement51.sqrt_ratio_i FieldElement51.ONE v).1 = true
  rw [law.2.1, field51_one.2]
  have check := invsqrt_check_square (fieldToField v) nonzero square
  have cases : fieldToField v * (sqrtRatioCandidate 1 (fieldToField v))^2 = 1 ∨
      fieldToField v * (sqrtRatioCandidate 1 (fieldToField v))^2 = -1 := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (check.trans (one_pow 2).symm)
  rcases cases with correct | flipped
  · simp only [sqrtRatioCorrection, correct, decide_true, Bool.true_or]
  · simp only [sqrtRatioCorrection, flipped, decide_true, Bool.or_true]

/-- A zero field input returns a zero root in the direct source computation. -/
theorem field51_invsqrt_zero (v : FieldElement51) (hv : v.Bounded 54)
    (zero : fieldToField v = 0) :
    fieldToField (FieldElement51.invsqrt v).2 = 0 := by
  have law := field51_sqrt_ratio_i_value FieldElement51.ONE v
    (field51_bounded_mono field51_one.1 (by decide)) hv
  change fieldToField (FieldElement51.sqrt_ratio_i FieldElement51.ONE v).2 = 0
  rw [law.2.2, field51_one.2, zero]
  simp [sqrtRatioCandidate, sqrtRatioCorrection, abs_edwards]

end Solanalib.Math.Curve25519Dalek
