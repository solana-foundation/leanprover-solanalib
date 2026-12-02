import Solanalib.Math.Curve25519Dalek.Straus
import Solanalib.Math.Curve25519Dalek.Ristretto.Group
import Solanalib.Specs.Curve25519Dalek.Ristretto

/-!
# Direct Ristretto values and the existing quotient group

The source extended point represents an element of `2E`; its Ristretto value is the class
modulo the existing four-torsion subgroup. The identity and three-term multiplication laws
below follow from the actual direct operations and the group mathematics.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

/-- A source Ristretto representation and its mathematical quotient value. -/
def RistrettoRep (a : RistrettoPoint) (g : RistrettoGroup) : Prop :=
  ∃ P : twoE, ExtendedRep a.point P.val ∧ mk P = g

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

attribute [local irreducible] FieldElement51.mul FieldElement51.ct_eq fieldToField

/-- The returned source equality Boolean is exactly its two cross-product tests. -/
theorem ristretto_ct_eq_value (a b : RistrettoPoint)
    (ha : a.point.Bounded 53) (hb : b.point.Bounded 53) :
    a.ct_eq b = true ↔
      fieldToField a.point.X * fieldToField b.point.Y =
        fieldToField a.point.Y * fieldToField b.point.X ∨
      fieldToField a.point.X * fieldToField b.point.X =
        fieldToField a.point.Y * fieldToField b.point.Y := by
  have xy := field51_mul_value a.point.X b.point.Y (widen ha.1) (widen hb.2.1)
  have yx := field51_mul_value a.point.Y b.point.X (widen ha.2.1) (widen hb.1)
  have xx := field51_mul_value a.point.X b.point.X (widen ha.1) (widen hb.1)
  have yy := field51_mul_value a.point.Y b.point.Y (widen ha.2.1) (widen hb.2.1)
  simp only [RistrettoPoint.ct_eq, Bool.or_eq_true,
    field51_ct_eq_value _ _ (widen xy.1) (widen yx.1),
    field51_ct_eq_value _ _ (widen xx.1) (widen yy.1), xy.2, yx.2, xx.2, yy.2]

private theorem double_zero_iff_x_zero (P : Point Ed25519) :
    (2 : Nat) • P = 0 ↔ P.x = 0 := by
  constructor
  · intro zero
    rcases (two_nsmul_eq_zero_iff P).mp zero with equal | equal
    · rw [equal, zero_x]
    · rw [equal]; decide +kernel
  · intro hx
    have negP : -P = P := by
      apply Point.ext
      · simp only [neg_x, hx, neg_zero]
      · rfl
    rw [two_nsmul]
    calc
      P + P = -P + P := congrArg (fun Q => Q + P) negP.symm
      _ = 0 := neg_add_cancel P

/-- Four-torsion on the complete Edwards curve is precisely the union of the two axes. -/
theorem four_zero_iff_axis (P : Point Ed25519) :
    (4 : Nat) • P = 0 ↔ P.x = 0 ∨ P.y = 0 := by
  rw [show (4 : Nat) = 2 * 2 from rfl, mul_smul, double_zero_iff_x_zero, two_nsmul, add_x]
  have denominator := (Ed25519.denomsNeZero P P).1
  rw [div_eq_zero_iff, or_iff_left denominator]
  rw [show P.x * P.y + P.y * P.x = 2 * (P.x * P.y) by ring,
    mul_eq_zero, or_iff_right (by decide : (2 : CurveField) ≠ 0), mul_eq_zero]

/-- Zero in the reused Ristretto quotient has exactly the source identity-test criterion. -/
theorem ristretto_mk_zero_iff_axis (P : twoE) :
    mk P = 0 ↔ P.val.x = 0 ∨ P.val.y = 0 := by
  rw [mk, QuotientAddGroup.eq_zero_iff]
  change P.val ∈ torsionT ↔ _
  rw [mem_torsionT_iff, four_zero_iff_axis]

/-- The actual source identity test detects zero for every valid Ristretto representation. -/
theorem ristretto_is_identity_iff {a : RistrettoPoint} {g : RistrettoGroup}
    (valid : RistrettoRep a g) : a.isIdentity = true ↔ g = 0 := by
  obtain ⟨P, rep, rfl⟩ := valid
  rw [RistrettoPoint.isIdentity,
    ristretto_ct_eq_value a RistrettoPoint.identity rep.bounded extended_identity_rep.bounded]
  simp only [RistrettoPoint.identity, EdwardsPoint.identity, field51_one.2, field51_zero.2,
    mul_one, mul_zero, rep.x_eq, rep.y_eq, mul_eq_zero, rep.z_ne, or_false,
    ristretto_mk_zero_iff_axis]
  rw [eq_comm (a := (0 : CurveField)) (b := P.val.y * fieldToField a.point.Z)]
  simp only [mul_eq_zero, rep.z_ne, or_false]

/-- The direct Ristretto wrapper represents the existing scalar-field linear combination. -/
theorem ristretto_msm_rep (scalars : Vector Scalar.Value 3) (points : Vector RistrettoPoint 3)
    (g₀ g₁ g₂ : RistrettoGroup)
    (h₀ : RistrettoRep points[0] g₀) (h₁ : RistrettoRep points[1] g₁)
    (h₂ : RistrettoRep points[2] g₂)
    (s₀ : scalars[0].WF) (s₁ : scalars[1].WF) (s₂ : scalars[2].WF) :
    RistrettoRep (RistrettoPoint.vartimeMultiscalarMul scalars points)
      (scalarToField scalars[0] • g₀ + scalarToField scalars[1] • g₁ +
        scalarToField scalars[2] • g₂) := by
  obtain ⟨P₀, rep₀, rfl⟩ := h₀
  obtain ⟨P₁, rep₁, rfl⟩ := h₁
  obtain ⟨P₂, rep₂, rfl⟩ := h₂
  have raw := straus_rep scalars (points.map RistrettoPoint.point) P₀.val P₁.val P₂.val
    (by simpa only [Vector.getElem_map] using rep₀)
    (by simpa only [Vector.getElem_map] using rep₁)
    (by simpa only [Vector.getElem_map] using rep₂) s₀ s₁ s₂
  let P : twoE := (scalarBytesNat scalars[0] : Int) • P₀ +
    (scalarBytesNat scalars[1] : Int) • P₁ + (scalarBytesNat scalars[2] : Int) • P₂
  refine ⟨P, ?_, ?_⟩
  · simpa only [P, RistrettoPoint.vartimeMultiscalarMul, AddSubgroup.coe_add,
      AddSubgroup.coe_zsmul] using raw
  · simp only [P, mk, QuotientAddGroup.mk_add, scalarToField,
      Nat.cast_smul_eq_nsmul, QuotientAddGroup.mk_nsmul]

end Solanalib.Math.Curve25519Dalek
