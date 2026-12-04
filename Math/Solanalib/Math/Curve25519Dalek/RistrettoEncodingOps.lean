import Solanalib.Math.Curve25519Dalek.RistrettoDecoding

/-!
# The actual source compression arithmetic

The helpers below name subexpressions of the direct source implementation. The byte result
is definitionally the same operation. Every limb operation is then related to its field
value, without assuming a compression contract or omitting either rotation branch.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards curve25519_dalek.math

namespace RistrettoEncoding

/-- The argument passed to the source inverse-square-root operation. -/
def argument (a : RistrettoPoint) : FieldElement51 :=
  let u1 := FieldElement51.mul (FieldElement51.add a.point.Z a.point.Y)
    (FieldElement51.sub a.point.Z a.point.Y)
  let u2 := FieldElement51.mul a.point.X a.point.Y
  FieldElement51.mul u1 (FieldElement51.square u2)

/-- The final source field element, before its canonical byte serialization. -/
def encodedField (a : RistrettoPoint) : FieldElement51 :=
  let X := a.point.X
  let Y := a.point.Y
  let Z := a.point.Z
  let T := a.point.T
  let u1 := FieldElement51.mul (FieldElement51.add Z Y) (FieldElement51.sub Z Y)
  let u2 := FieldElement51.mul X Y
  let I := (FieldElement51.invsqrt (argument a)).2
  let i1 := FieldElement51.mul I u1
  let i2 := FieldElement51.mul I u2
  let zInv := FieldElement51.mul i1 (FieldElement51.mul i2 T)
  let iX := FieldElement51.mul X Constants.SQRT_M1
  let iY := FieldElement51.mul Y Constants.SQRT_M1
  let enchanted := FieldElement51.mul i1 Constants.INVSQRT_A_MINUS_D
  let rotate := FieldElement51.is_negative (FieldElement51.mul T zInv)
  let X := FieldElement51.conditionalSelect X iY rotate
  let Y := FieldElement51.conditionalSelect Y iX rotate
  let denominator := FieldElement51.conditionalSelect i2 enchanted rotate
  let Y := FieldElement51.conditionalNegate Y
    (FieldElement51.is_negative (FieldElement51.mul X zInv))
  let s := FieldElement51.mul denominator (FieldElement51.sub Z Y)
  FieldElement51.conditionalNegate s (FieldElement51.is_negative s)

/-- Naming the final field subexpression changes no computation. -/
theorem compress_eq_as_bytes (a : RistrettoPoint) :
    a.compress = FieldElement51.as_bytes (encodedField a) := by
  rfl

/-- The mathematical field expression of compression, with its computed root as an input. -/
def formula (X Y Z T I magic : CurveField) : CurveField :=
  let u1 := (Z + Y) * (Z - Y)
  let u2 := X * Y
  let i1 := I * u1
  let i2 := I * u2
  let zInv := i1 * (i2 * T)
  let rotate := is_negative (T * zInv)
  let x := if rotate then Y * sqrt_m1 else X
  let y := if rotate then X * sqrt_m1 else Y
  let denominator := if rotate then i1 * magic else i2
  let y := if is_negative (x * zInv) then -y else y
  abs_edwards (denominator * (Z - y))

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

/-- The rotation denominator constant obeys the source limb bounds. -/
theorem magic_bounded : Constants.INVSQRT_A_MINUS_D.Bounded 51 := by
  intro i
  fin_cases i <;> decide

attribute [local irreducible] FieldElement51.mul FieldElement51.square FieldElement51.add
  FieldElement51.sub FieldElement51.negate FieldElement51.invsqrt
  FieldElement51.is_negative FieldElement51.conditionalNegate fieldToField

/-- The direct root argument is bounded and equals its projective field expression,
including source inputs with unreduced 53-bit coordinate limbs. -/
theorem argument_value (a : RistrettoPoint) (ha : a.point.Bounded 53) :
    (argument a).Bounded 52 ∧
      fieldToField (argument a) =
        ((fieldToField a.point.Z)^2 - (fieldToField a.point.Y)^2) *
          (fieldToField a.point.X * fieldToField a.point.Y)^2 := by
  have plusBound := field51_add_bounded a.point.Z a.point.Y ha.2.2.1 ha.2.1 (by decide)
  have plusLaw := field51_add_value a.point.Z a.point.Y (widen ha.2.2.1) (widen ha.2.1)
  have minusLaw := field51_sub_value a.point.Z a.point.Y (widen ha.2.2.1) (widen ha.2.1)
  have u1Law := field51_mul_value _ _ (widen plusBound) (widen minusLaw.1)
  have u2Law := field51_mul_value a.point.X a.point.Y (widen ha.1) (widen ha.2.1)
  have u2sqLaw := field51_square_value _ (widen u2Law.1)
  have argumentLaw := field51_mul_value _ _ (widen u1Law.1) (widen u2sqLaw.1)
  refine ⟨argumentLaw.1, ?_⟩
  change fieldToField (FieldElement51.mul _ _) = _
  rw [argumentLaw.2, u1Law.2, u2sqLaw.2, u2Law.2, plusLaw, minusLaw.2]
  ring

/-- Each concrete field operation in source compression has its intended field value. -/
theorem encodedField_value (a : RistrettoPoint) (ha : a.point.Bounded 53) :
    (encodedField a).Bounded 52 ∧
      fieldToField (encodedField a) = formula (fieldToField a.point.X)
        (fieldToField a.point.Y) (fieldToField a.point.Z) (fieldToField a.point.T)
        (fieldToField (FieldElement51.invsqrt (argument a)).2)
        (fieldToField Constants.INVSQRT_A_MINUS_D) := by
  let plus := FieldElement51.add a.point.Z a.point.Y
  let minus := FieldElement51.sub a.point.Z a.point.Y
  have plusBound := field51_add_bounded a.point.Z a.point.Y ha.2.2.1 ha.2.1 (by decide)
  have plusLaw := field51_add_value a.point.Z a.point.Y (widen ha.2.2.1) (widen ha.2.1)
  have minusLaw := field51_sub_value a.point.Z a.point.Y (widen ha.2.2.1) (widen ha.2.1)
  let u1 := FieldElement51.mul plus minus
  have u1Law := field51_mul_value plus minus (widen plusBound) (widen minusLaw.1)
  let u2 := FieldElement51.mul a.point.X a.point.Y
  have u2Law := field51_mul_value a.point.X a.point.Y (widen ha.1) (widen ha.2.1)
  let I := (FieldElement51.invsqrt (argument a)).2
  have iBound : I.Bounded 52 := by
    simpa only [I, FieldElement51.invsqrt] using
      (field51_sqrt_ratio_i_value FieldElement51.ONE (argument a)
        (widen field51_one.1) (widen (argument_value a ha).1)).1
  let i1 := FieldElement51.mul I u1
  have i1Law := field51_mul_value I u1 (widen iBound) (widen u1Law.1)
  let i2 := FieldElement51.mul I u2
  have i2Law := field51_mul_value I u2 (widen iBound) (widen u2Law.1)
  let i2t := FieldElement51.mul i2 a.point.T
  have i2tLaw := field51_mul_value i2 a.point.T (widen i2Law.1) (widen ha.2.2.2)
  let zInv := FieldElement51.mul i1 i2t
  have zInvLaw := field51_mul_value i1 i2t (widen i1Law.1) (widen i2tLaw.1)
  let iX := FieldElement51.mul a.point.X Constants.SQRT_M1
  have ixLaw := field51_mul_value a.point.X Constants.SQRT_M1
    (widen ha.1) (widen field51_sqrt_m1.1)
  let iY := FieldElement51.mul a.point.Y Constants.SQRT_M1
  have iyLaw := field51_mul_value a.point.Y Constants.SQRT_M1
    (widen ha.2.1) (widen field51_sqrt_m1.1)
  let enchanted := FieldElement51.mul i1 Constants.INVSQRT_A_MINUS_D
  have enchantedLaw := field51_mul_value i1 Constants.INVSQRT_A_MINUS_D
    (widen i1Law.1) (widen magic_bounded)
  let tInv := FieldElement51.mul a.point.T zInv
  have tInvLaw := field51_mul_value a.point.T zInv (widen ha.2.2.2) (widen zInvLaw.1)
  let rotate := FieldElement51.is_negative tInv
  let X := FieldElement51.conditionalSelect a.point.X iY rotate
  have xBound : X.Bounded 53 := field51_select_bounded _ _ _ ha.1 (widen iyLaw.1)
  let Y := FieldElement51.conditionalSelect a.point.Y iX rotate
  have yBound : Y.Bounded 53 := field51_select_bounded _ _ _ ha.2.1 (widen ixLaw.1)
  let denominator := FieldElement51.conditionalSelect i2 enchanted rotate
  have denBound : denominator.Bounded 52 := field51_select_bounded _ _ _ i2Law.1 enchantedLaw.1
  let xInv := FieldElement51.mul X zInv
  have xInvLaw := field51_mul_value X zInv (widen xBound) (widen zInvLaw.1)
  let signedY := FieldElement51.conditionalNegate Y (FieldElement51.is_negative xInv)
  have signedBound := (field51_conditionalNegate_value Y (widen yBound)
    (FieldElement51.is_negative xInv)).1
  have signedLaw := (field51_conditionalNegate_value Y (widen yBound)
    (FieldElement51.is_negative xInv)).2
  let finalMinus := FieldElement51.sub a.point.Z signedY
  have finalMinusLaw := field51_sub_value a.point.Z signedY
    (widen ha.2.2.1) (widen signedBound)
  let raw := FieldElement51.mul denominator finalMinus
  have rawLaw := field51_mul_value denominator finalMinus (widen denBound) (widen finalMinusLaw.1)
  change (FieldElement51.conditionalNegate raw (FieldElement51.is_negative raw)).Bounded 52 ∧ _
  refine ⟨field51_conditionalNegate_bounded raw rawLaw.1 _, ?_⟩
  change fieldToField (FieldElement51.conditionalNegate raw _) = _
  rw [field51_abs_value raw (widen rawLaw.1), rawLaw.2, finalMinusLaw.2, signedLaw,
    field51_is_negative_value xInv (widen xInvLaw.1), xInvLaw.2]
  simp only [denominator, Y, X, field51_select_value]
  rw [iyLaw.2, ixLaw.2, enchantedLaw.2, field51_sqrt_m1.2]
  have rotateValue : rotate = is_negative (fieldToField a.point.T * fieldToField zInv) := by
    dsimp only [rotate]
    rw [field51_is_negative_value tInv (widen tInvLaw.1), tInvLaw.2]
  rw [rotateValue, zInvLaw.2, i2tLaw.2, i1Law.2, i2Law.2, u1Law.2,
    u2Law.2, plusLaw, minusLaw.2]
  rfl

end RistrettoEncoding

end Solanalib.Math.Curve25519Dalek
