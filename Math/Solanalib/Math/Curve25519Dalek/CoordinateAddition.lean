import Solanalib.Math.Curve25519Dalek.CoordinateDoubling

/-!
# Direct cached-point addition and subtraction

The existing mixed-coordinate proofs factor the outputs by `2 Z₁ Z₂`. These proofs
apply that argument to the exact direct field operations, including their limb bounds.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

attribute [local irreducible] FieldElement51.mul FieldElement51.add FieldElement51.sub
  fieldToField

/-- Exact coordinate values and output bounds for the source addition body. -/
theorem extended_add_niels_values (a : EdwardsPoint) (b : ProjectiveNielsPoint)
    (ha : a.Bounded 53) (hb : b.Bounded 54) :
    (a.add_niels b).Bounded 54 ∧
      fieldToField (a.add_niels b).X =
        (fieldToField a.Y + fieldToField a.X) * fieldToField b.Y_plus_X -
          (fieldToField a.Y - fieldToField a.X) * fieldToField b.Y_minus_X ∧
      fieldToField (a.add_niels b).Y =
        (fieldToField a.Y + fieldToField a.X) * fieldToField b.Y_plus_X +
          (fieldToField a.Y - fieldToField a.X) * fieldToField b.Y_minus_X ∧
      fieldToField (a.add_niels b).Z =
        2 * fieldToField a.Z * fieldToField b.Z + fieldToField a.T * fieldToField b.T2d ∧
      fieldToField (a.add_niels b).T =
        2 * fieldToField a.Z * fieldToField b.Z - fieldToField a.T * fieldToField b.T2d := by
  let plus := FieldElement51.add a.Y a.X
  let minus := FieldElement51.sub a.Y a.X
  have plusBound := field51_add_bounded a.Y a.X ha.2.1 ha.1 (by decide)
  have plusValue := field51_add_value a.Y a.X (widen ha.2.1) (widen ha.1)
  have minusLaw := field51_sub_value a.Y a.X (widen ha.2.1) (widen ha.1)
  let PP := FieldElement51.mul plus b.Y_plus_X
  let MM := FieldElement51.mul minus b.Y_minus_X
  let TT2d := FieldElement51.mul a.T b.T2d
  let ZZ := FieldElement51.mul a.Z b.Z
  have pp := field51_mul_value plus b.Y_plus_X (widen plusBound) (widen hb.1)
  have mm := field51_mul_value minus b.Y_minus_X (widen minusLaw.1) (widen hb.2.1)
  have tt := field51_mul_value a.T b.T2d (widen ha.2.2.2) (widen hb.2.2.2)
  have zz := field51_mul_value a.Z b.Z (widen ha.2.2.1) (widen hb.2.2.1)
  let ZZ2 := FieldElement51.add ZZ ZZ
  have zz2Bound := field51_add_bounded ZZ ZZ zz.1 zz.1 (by decide)
  have zz2Value := field51_add_value ZZ ZZ (widen zz.1) (widen zz.1)
  have xLaw := field51_sub_value PP MM (widen pp.1) (widen mm.1)
  have yBound := field51_add_bounded PP MM pp.1 mm.1 (by decide)
  have yValue := field51_add_value PP MM (widen pp.1) (widen mm.1)
  have outAddBound := field51_add_bounded ZZ2 TT2d zz2Bound (widen tt.1) (by decide)
  have outAddValue := field51_add_value ZZ2 TT2d (widen zz2Bound) (widen tt.1)
  have outSubLaw := field51_sub_value ZZ2 TT2d (widen zz2Bound) (widen tt.1)
  refine ⟨⟨widen xLaw.1, widen yBound, outAddBound, widen outSubLaw.1⟩, ?_, ?_, ?_, ?_⟩
  · change fieldToField (FieldElement51.sub PP MM) = _
    rw [xLaw.2, pp.2, mm.2, plusValue, minusLaw.2]
  · change fieldToField (FieldElement51.add PP MM) = _
    rw [yValue, pp.2, mm.2, plusValue, minusLaw.2]
  · change fieldToField (FieldElement51.add ZZ2 TT2d) = _
    rw [outAddValue, zz2Value, zz.2, tt.2]
    ring
  · change fieldToField (FieldElement51.sub ZZ2 TT2d) = _
    rw [outSubLaw.2, zz2Value, zz.2, tt.2]
    ring

/-- Exact coordinate values and output bounds for the source subtraction body. -/
theorem extended_sub_niels_values (a : EdwardsPoint) (b : ProjectiveNielsPoint)
    (ha : a.Bounded 53) (hb : b.Bounded 54) :
    (a.sub_niels b).Bounded 54 ∧
      fieldToField (a.sub_niels b).X =
        (fieldToField a.Y + fieldToField a.X) * fieldToField b.Y_minus_X -
          (fieldToField a.Y - fieldToField a.X) * fieldToField b.Y_plus_X ∧
      fieldToField (a.sub_niels b).Y =
        (fieldToField a.Y + fieldToField a.X) * fieldToField b.Y_minus_X +
          (fieldToField a.Y - fieldToField a.X) * fieldToField b.Y_plus_X ∧
      fieldToField (a.sub_niels b).Z =
        2 * fieldToField a.Z * fieldToField b.Z - fieldToField a.T * fieldToField b.T2d ∧
      fieldToField (a.sub_niels b).T =
        2 * fieldToField a.Z * fieldToField b.Z + fieldToField a.T * fieldToField b.T2d := by
  let plus := FieldElement51.add a.Y a.X
  let minus := FieldElement51.sub a.Y a.X
  have plusBound := field51_add_bounded a.Y a.X ha.2.1 ha.1 (by decide)
  have plusValue := field51_add_value a.Y a.X (widen ha.2.1) (widen ha.1)
  have minusLaw := field51_sub_value a.Y a.X (widen ha.2.1) (widen ha.1)
  let PP := FieldElement51.mul plus b.Y_minus_X
  let MM := FieldElement51.mul minus b.Y_plus_X
  let TT2d := FieldElement51.mul a.T b.T2d
  let ZZ := FieldElement51.mul a.Z b.Z
  have pp := field51_mul_value plus b.Y_minus_X (widen plusBound) (widen hb.2.1)
  have mm := field51_mul_value minus b.Y_plus_X (widen minusLaw.1) (widen hb.1)
  have tt := field51_mul_value a.T b.T2d (widen ha.2.2.2) (widen hb.2.2.2)
  have zz := field51_mul_value a.Z b.Z (widen ha.2.2.1) (widen hb.2.2.1)
  let ZZ2 := FieldElement51.add ZZ ZZ
  have zz2Bound := field51_add_bounded ZZ ZZ zz.1 zz.1 (by decide)
  have zz2Value := field51_add_value ZZ ZZ (widen zz.1) (widen zz.1)
  have xLaw := field51_sub_value PP MM (widen pp.1) (widen mm.1)
  have yBound := field51_add_bounded PP MM pp.1 mm.1 (by decide)
  have yValue := field51_add_value PP MM (widen pp.1) (widen mm.1)
  have outAddBound := field51_add_bounded ZZ2 TT2d zz2Bound (widen tt.1) (by decide)
  have outAddValue := field51_add_value ZZ2 TT2d (widen zz2Bound) (widen tt.1)
  have outSubLaw := field51_sub_value ZZ2 TT2d (widen zz2Bound) (widen tt.1)
  refine ⟨⟨widen xLaw.1, widen yBound, widen outSubLaw.1, outAddBound⟩, ?_, ?_, ?_, ?_⟩
  · change fieldToField (FieldElement51.sub PP MM) = _
    rw [xLaw.2, pp.2, mm.2, plusValue, minusLaw.2]
  · change fieldToField (FieldElement51.add PP MM) = _
    rw [yValue, pp.2, mm.2, plusValue, minusLaw.2]
  · change fieldToField (FieldElement51.sub ZZ2 TT2d) = _
    rw [outSubLaw.2, zz2Value, zz.2, tt.2]
    ring
  · change fieldToField (FieldElement51.add ZZ2 TT2d) = _
    rw [outAddValue, zz2Value, zz.2, tt.2]
    ring

private theorem completed_rep_of_add_formulas
    (c : CompletedPoint) (P Q : Point Ed25519) (u v : CurveField)
    (bounded : c.Bounded 54) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : fieldToField c.X = 2 * u * v * (P.x * Q.y + P.y * Q.x))
    (hy : fieldToField c.Y = 2 * u * v * (P.y * Q.y + P.x * Q.x))
    (hz : fieldToField c.Z = 2 * u * v * (1 + Ed25519.d * P.x * Q.x * P.y * Q.y))
    (ht : fieldToField c.T = 2 * u * v * (1 - Ed25519.d * P.x * Q.x * P.y * Q.y)) :
    CompletedRep c (P + Q) := by
  obtain ⟨denPlus, denMinus⟩ := Ed25519.denomsNeZero P Q
  have common : 2 * u * v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide : (2 : CurveField) ≠ 0) hu) hv
  refine ⟨bounded, ?_, ?_, ?_, ?_⟩
  · rw [hz]; exact mul_ne_zero common denPlus
  · rw [ht]; exact mul_ne_zero common denMinus
  · rw [hx, hz, add_x]
    rw [div_mul_scaled _ _ _ denPlus]
    ring
  · rw [hy, ht, add_y, show Ed25519.a = (-1 : CurveField) from rfl]
    rw [div_mul_scaled _ _ _ denMinus]
    ring

/-- The actual addition body implements the existing Edwards group addition. -/
theorem extended_add_niels_rep {a : EdwardsPoint} {b : ProjectiveNielsPoint}
    {P Q : Point Ed25519} (ha : ExtendedRep a P) (hb : NielsRep b Q) :
    CompletedRep (a.add_niels b) (P + Q) := by
  obtain ⟨bounded, hx, hy, hz, ht⟩ := extended_add_niels_values a b ha.bounded hb.bounded
  apply completed_rep_of_add_formulas _ P Q (fieldToField a.Z) (fieldToField b.Z)
    bounded ha.z_ne hb.z_ne
  · rw [hx, ha.x_eq, ha.y_eq, hb.plus_eq, hb.minus_eq]; ring
  · rw [hy, ha.x_eq, ha.y_eq, hb.plus_eq, hb.minus_eq]; ring
  · rw [hz, ha.t_eq, hb.t_eq]; ring
  · rw [ht, ha.t_eq, hb.t_eq]; ring

/-- The separate source subtraction body implements subtraction in the same group. -/
theorem extended_sub_niels_rep {a : EdwardsPoint} {b : ProjectiveNielsPoint}
    {P Q : Point Ed25519} (ha : ExtendedRep a P) (hb : NielsRep b Q) :
    CompletedRep (a.sub_niels b) (P - Q) := by
  obtain ⟨bounded, hx, hy, hz, ht⟩ := extended_sub_niels_values a b ha.bounded hb.bounded
  rw [sub_eq_add_neg]
  apply completed_rep_of_add_formulas _ P (-Q) (fieldToField a.Z) (fieldToField b.Z)
    bounded ha.z_ne hb.z_ne
  · rw [hx, ha.x_eq, ha.y_eq, hb.plus_eq, hb.minus_eq, neg_x, neg_y]; ring
  · rw [hy, ha.x_eq, ha.y_eq, hb.plus_eq, hb.minus_eq, neg_x, neg_y]; ring
  · rw [hz, ha.t_eq, hb.t_eq, neg_x, neg_y]; ring
  · rw [ht, ha.t_eq, hb.t_eq, neg_x, neg_y]; ring

end Solanalib.Math.Curve25519Dalek
