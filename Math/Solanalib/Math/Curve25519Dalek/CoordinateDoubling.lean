import Solanalib.Math.Curve25519Dalek.CoordinateBridge

/-!
# Direct projective doubling

The doubling argument factors the two completed denominators using the Edwards
curve equation. The direct field-operation theorems establish its input equations.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

attribute [local irreducible] FieldElement51.square FieldElement51.square2
  FieldElement51.add FieldElement51.sub fieldToField

/-- Exact field values and usable limb bounds for the source doubling body. -/
theorem projective_double_values (a : ProjectivePoint) (h : a.Bounded 53) :
    a.double.Bounded 54 ∧
      fieldToField a.double.X = 2 * fieldToField a.X * fieldToField a.Y ∧
      fieldToField a.double.Y = (fieldToField a.Y)^2 + (fieldToField a.X)^2 ∧
      fieldToField a.double.Z = (fieldToField a.Y)^2 - (fieldToField a.X)^2 ∧
      fieldToField a.double.T = 2 * (fieldToField a.Z)^2 - fieldToField a.double.Z := by
  let XX := FieldElement51.square a.X
  let YY := FieldElement51.square a.Y
  let ZZ2 := FieldElement51.square2 a.Z
  have xx := field51_square_value a.X (widen h.1)
  have yy := field51_square_value a.Y (widen h.2.1)
  have zz := field51_square2_value a.Z (widen h.2.2)
  let sum := FieldElement51.add a.X a.Y
  have sumBound := field51_add_bounded a.X a.Y h.1 h.2.1 (by decide)
  have sumValue := field51_add_value a.X a.Y (widen h.1) (widen h.2.1)
  let sumSq := FieldElement51.square sum
  have sumSqLaw := field51_square_value sum (widen sumBound)
  let yyPlusXx := FieldElement51.add YY XX
  have plusBound := field51_add_bounded YY XX yy.1 xx.1 (by decide)
  have plusValue := field51_add_value YY XX (widen yy.1) (widen xx.1)
  let yyMinusXx := FieldElement51.sub YY XX
  have minusLaw := field51_sub_value YY XX (widen yy.1) (widen xx.1)
  have xLaw := field51_sub_value sumSq yyPlusXx (widen sumSqLaw.1) (widen plusBound)
  have tLaw := field51_sub_value ZZ2 yyMinusXx (widen zz.1) (widen minusLaw.1)
  refine ⟨⟨widen xLaw.1, widen plusBound, widen minusLaw.1, widen tLaw.1⟩,
    ?_, ?_, ?_, ?_⟩
  · change fieldToField (FieldElement51.sub sumSq yyPlusXx) = _
    rw [xLaw.2, sumSqLaw.2, sumValue, plusValue, xx.2, yy.2]
    ring
  · change fieldToField yyPlusXx = _
    rw [plusValue, yy.2, xx.2]
  · change fieldToField yyMinusXx = _
    rw [minusLaw.2, yy.2, xx.2]
  · change fieldToField (FieldElement51.sub ZZ2 yyMinusXx) =
      2 * (fieldToField a.Z)^2 - fieldToField yyMinusXx
    rw [tLaw.2, zz.2]

/-- Source doubling implements addition to oneself in the existing Edwards group. -/
theorem projective_double_rep {a : ProjectivePoint} {P : Point Ed25519}
    (h : ProjectiveRep a P) : CompletedRep a.double (P + P) := by
  obtain ⟨bounded, hx, hy, hz, ht⟩ := projective_double_values a h.bounded
  obtain ⟨denPlus, denMinus⟩ := Ed25519.denomsNeZero P P
  have curve : P.y^2 - P.x^2 =
      1 + Ed25519.d * P.x * P.x * P.y * P.y := by
    have hp := P.on_curve
    change -1 * P.x^2 + P.y^2 = 1 + Ed25519.d * P.x^2 * P.y^2 at hp
    linear_combination hp
  have zFactor : fieldToField a.double.Z = (fieldToField a.Z)^2 *
      (1 + Ed25519.d * P.x * P.x * P.y * P.y) := by
    rw [hz, h.x_eq, h.y_eq]
    linear_combination (fieldToField a.Z)^2 * curve
  have tFactor : fieldToField a.double.T = (fieldToField a.Z)^2 *
      (1 - Ed25519.d * P.x * P.x * P.y * P.y) := by
    rw [ht, zFactor]
    ring
  refine ⟨bounded, ?_, ?_, ?_, ?_⟩
  · rw [zFactor]
    exact mul_ne_zero (pow_ne_zero 2 h.z_ne) denPlus
  · rw [tFactor]
    exact mul_ne_zero (pow_ne_zero 2 h.z_ne) denMinus
  · rw [hx, h.x_eq, h.y_eq, add_x, zFactor]
    rw [div_mul_scaled _ _ _ denPlus]
    ring
  · rw [hy, h.x_eq, h.y_eq, add_y, tFactor]
    rw [show Ed25519.a = (-1 : CurveField) from rfl]
    rw [div_mul_scaled _ _ _ denMinus]
    ring

/-- The source extended wrapper preserves the group doubling law. -/
theorem extended_double_rep {a : EdwardsPoint} {P : Point Ed25519}
    (h : ExtendedRep a P) : ExtendedRep a.double (P + P) :=
  completed_as_extended_rep (projective_double_rep (extended_as_projective_rep h))

end Solanalib.Math.Curve25519Dalek
