import Solanalib.Math.Curve25519Dalek.RistrettoBridge
import Solanalib.Math.Curve25519Dalek.Basic

/-!
# Coordinates of equal Ristretto classes

The quotient identifies exactly the pairs of even Edwards points satisfying either of the
two cross-product equations used by the direct Ristretto equality test.
-/

namespace Solanalib.Math.Curve25519Dalek

open Edwards

/-- Two even Edwards points have the same Ristretto class exactly when one of the two source
cross-product comparisons holds. The complete Edwards group law needs no coordinate-nonzero
premises. -/
theorem ristretto_mk_eq_iff_cross_products (P Q : twoE) :
    mk P = mk Q ↔
      P.val.x * Q.val.y = P.val.y * Q.val.x ∨
      P.val.x * Q.val.x = P.val.y * Q.val.y := by
  rw [mk_eq_mk_iff]
  change (-P.val + Q.val) ∈ torsionT ↔ _
  rw [mem_torsionT_iff, four_zero_iff_axis, add_x, add_y]
  rw [div_eq_zero_iff, or_iff_left (Ed25519.denomsNeZero (-P.val) Q.val).1,
    div_eq_zero_iff, or_iff_left (Ed25519.denomsNeZero (-P.val) Q.val).2]
  simp only [neg_x, neg_y, show Ed25519.a = -1 from rfl, neg_mul, one_mul, neg_neg]
  apply or_congr
  · constructor <;> intro equal <;> linear_combination -equal
  · constructor <;> intro equal <;> linear_combination -equal

end Solanalib.Math.Curve25519Dalek
