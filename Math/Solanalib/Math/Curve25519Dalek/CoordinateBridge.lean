import Solanalib.Math.Curve25519Dalek.FieldSqrt
import Solanalib.Math.Curve25519Dalek.Edwards.Curve
import Solanalib.Specs.Curve25519Dalek.CurveModels

/-!
# Direct coordinate representations

The coordinate relations use a nonzero projective denominator and the affine
Edwards group. They connect that mathematics to the direct limb structures.
Bounds describe source representations; the equations describe the represented point.
Extended and projective inputs admit a 53-bit limb domain. Field products
establish a 52-bit output bound, which also satisfies these relations.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek
open Edwards

/-- A bounded source projective value represents an affine Edwards point. -/
structure ProjectiveRep (a : ProjectivePoint) (P : Point Ed25519) : Prop where
  bounded : a.Bounded 53
  z_ne : fieldToField a.Z ≠ 0
  x_eq : fieldToField a.X = P.x * fieldToField a.Z
  y_eq : fieldToField a.Y = P.y * fieldToField a.Z

/-- A bounded source extended value includes the redundant product-coordinate equation. -/
structure ExtendedRep (a : EdwardsPoint) (P : Point Ed25519) : Prop where
  bounded : a.Bounded 53
  z_ne : fieldToField a.Z ≠ 0
  x_eq : fieldToField a.X = P.x * fieldToField a.Z
  y_eq : fieldToField a.Y = P.y * fieldToField a.Z
  t_eq : fieldToField a.T = P.x * P.y * fieldToField a.Z

/-- Completed coordinates have two nonzero projective denominators. -/
structure CompletedRep (a : CompletedPoint) (P : Point Ed25519) : Prop where
  bounded : a.Bounded 54
  z_ne : fieldToField a.Z ≠ 0
  t_ne : fieldToField a.T ≠ 0
  x_eq : fieldToField a.X = P.x * fieldToField a.Z
  y_eq : fieldToField a.Y = P.y * fieldToField a.T

/-- The cached coordinates used by the actual width-five table. -/
structure NielsRep (a : ProjectiveNielsPoint) (P : Point Ed25519) : Prop where
  bounded : a.Bounded 54
  z_ne : fieldToField a.Z ≠ 0
  plus_eq : fieldToField a.Y_plus_X = (P.y + P.x) * fieldToField a.Z
  minus_eq : fieldToField a.Y_minus_X = (P.y - P.x) * fieldToField a.Z
  t_eq : fieldToField a.T2d = 2 * Ed25519.d * P.x * P.y * fieldToField a.Z

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

attribute [local irreducible] FieldElement51.mul FieldElement51.square
  FieldElement51.add FieldElement51.sub fieldToField

/-- The direct projective identity represents the group identity. -/
theorem projective_identity_rep : ProjectiveRep ProjectivePoint.identity 0 := by
  refine ⟨⟨widen field51_zero.1, widen field51_one.1, widen field51_one.1⟩, ?_, ?_, ?_⟩
  · exact field51_one.2 ▸ one_ne_zero
  · simp only [ProjectivePoint.identity, field51_zero.2, field51_one.2, zero_x, zero_mul]
  · simp only [ProjectivePoint.identity, field51_one.2, zero_y, one_mul]

/-- The direct extended identity represents the group identity. -/
theorem extended_identity_rep : ExtendedRep EdwardsPoint.identity 0 := by
  refine ⟨⟨widen field51_zero.1, widen field51_one.1, widen field51_one.1,
    widen field51_zero.1⟩, ?_, ?_, ?_, ?_⟩
  · exact field51_one.2 ▸ one_ne_zero
  · simp only [EdwardsPoint.identity, field51_zero.2, zero_x, zero_mul]
  · simp only [EdwardsPoint.identity, field51_one.2, zero_y, one_mul]
  · simp only [EdwardsPoint.identity, field51_zero.2, zero_x, zero_mul]

/-- The source projection discards only the redundant product coordinate. -/
theorem extended_as_projective_rep {a : EdwardsPoint} {P : Point Ed25519}
    (h : ExtendedRep a P) : ProjectiveRep a.as_projective P :=
  ⟨⟨h.bounded.1, h.bounded.2.1, h.bounded.2.2.1⟩, h.z_ne, h.x_eq, h.y_eq⟩

/-- The direct source conversion preserves the represented point and resets limb bounds. -/
theorem projective_as_extended_rep {a : ProjectivePoint} {P : Point Ed25519}
    (h : ProjectiveRep a P) : ExtendedRep a.as_extended P := by
  have hx := field51_mul_value a.X a.Z (widen h.bounded.1) (widen h.bounded.2.2)
  have hy := field51_mul_value a.Y a.Z (widen h.bounded.2.1) (widen h.bounded.2.2)
  have hz := field51_square_value a.Z (widen h.bounded.2.2)
  have ht := field51_mul_value a.X a.Y (widen h.bounded.1) (widen h.bounded.2.1)
  refine ⟨⟨widen hx.1, widen hy.1, widen hz.1, widen ht.1⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [ProjectivePoint.as_extended, hz.2] using pow_ne_zero 2 h.z_ne
  · simp only [ProjectivePoint.as_extended, hx.2, hz.2, h.x_eq]; ring
  · simp only [ProjectivePoint.as_extended, hy.2, hz.2, h.y_eq]; ring
  · simp only [ProjectivePoint.as_extended, ht.2, hz.2, h.x_eq, h.y_eq]; ring

/-- Direct completed-to-projective conversion preserves the point. -/
theorem completed_as_projective_rep {a : CompletedPoint} {P : Point Ed25519}
    (h : CompletedRep a P) : ProjectiveRep a.as_projective P := by
  have hx := field51_mul_value a.X a.T h.bounded.1 h.bounded.2.2.2
  have hy := field51_mul_value a.Y a.Z h.bounded.2.1 h.bounded.2.2.1
  have hz := field51_mul_value a.Z a.T h.bounded.2.2.1 h.bounded.2.2.2
  refine ⟨⟨widen hx.1, widen hy.1, widen hz.1⟩, ?_, ?_, ?_⟩
  · simpa only [CompletedPoint.as_projective, hz.2] using mul_ne_zero h.z_ne h.t_ne
  · simp only [CompletedPoint.as_projective, hx.2, hz.2, h.x_eq]; ring
  · simp only [CompletedPoint.as_projective, hy.2, hz.2, h.y_eq]; ring

/-- Direct completed-to-extended conversion proves the redundant coordinate too. -/
theorem completed_as_extended_rep {a : CompletedPoint} {P : Point Ed25519}
    (h : CompletedRep a P) : ExtendedRep a.as_extended P := by
  have hx := field51_mul_value a.X a.T h.bounded.1 h.bounded.2.2.2
  have hy := field51_mul_value a.Y a.Z h.bounded.2.1 h.bounded.2.2.1
  have hz := field51_mul_value a.Z a.T h.bounded.2.2.1 h.bounded.2.2.2
  have ht := field51_mul_value a.X a.Y h.bounded.1 h.bounded.2.1
  refine ⟨⟨widen hx.1, widen hy.1, widen hz.1, widen ht.1⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [CompletedPoint.as_extended, hz.2] using mul_ne_zero h.z_ne h.t_ne
  · simp only [CompletedPoint.as_extended, hx.2, hz.2, h.x_eq]; ring
  · simp only [CompletedPoint.as_extended, hy.2, hz.2, h.y_eq]; ring
  · simp only [CompletedPoint.as_extended, ht.2, hz.2, h.x_eq, h.y_eq]; ring

/-- Direct cached-coordinate conversion represents the same group element. -/
theorem extended_as_niels_rep {a : EdwardsPoint} {P : Point Ed25519}
    (h : ExtendedRep a P) : NielsRep a.as_projective_niels P := by
  have hpBound := field51_add_bounded a.Y a.X h.bounded.2.1 h.bounded.1 (by decide)
  have hp := field51_add_value a.Y a.X (widen h.bounded.2.1) (widen h.bounded.1)
  have hm := field51_sub_value a.Y a.X (widen h.bounded.2.1) (widen h.bounded.1)
  have ht := field51_mul_value a.T Constants.EDWARDS_D2 (widen h.bounded.2.2.2)
    (field51_bounded_mono field51_edwards_d2.1 (by decide))
  refine ⟨⟨hpBound, widen hm.1, widen h.bounded.2.2.1, widen ht.1⟩,
    h.z_ne, ?_, ?_, ?_⟩
  · simp only [EdwardsPoint.as_projective_niels, hp, h.x_eq, h.y_eq]; ring
  · simp only [EdwardsPoint.as_projective_niels, hm.2, h.x_eq, h.y_eq]; ring
  · simp only [EdwardsPoint.as_projective_niels, ht.2, h.t_eq, field51_edwards_d2.2,
      Ed25519]; ring

/-- Cancel an affine denominator after its projective scale has been restored. -/
theorem div_mul_scaled (x denominator scale : CurveField) (h : denominator ≠ 0) :
    x / denominator * (scale * denominator) = x * scale := by
  rw [mul_comm scale denominator, ← mul_assoc, div_mul_cancel₀ _ h]

end Solanalib.Math.Curve25519Dalek
