import Solanalib.Math.Curve25519Dalek.RistrettoDecodeGeometry

/-!
# Direct successful Ristretto decoding

All source field computations are connected to the existing decompression geometry.
A successful inverse-root check suffices for a bounded Edwards representation in `2E`.
The implementation retains the additional canonical, parity and nonzero-coordinate guards.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

private theorem widen {a : FieldElement51} {m n : Nat} (h : a.Bounded m)
    (width : m ≤ n := by decide) : a.Bounded n := field51_bounded_mono h width

attribute [local irreducible] FieldElement51.mul FieldElement51.square
  FieldElement51.add FieldElement51.sub FieldElement51.negate FieldElement51.invsqrt
  FieldElement51.conditionalNegate FieldElement51.is_negative FieldElement51.is_zero fieldToField

/-- The actual decoding coordinate calculation yields a point of `2E` whenever its
inverse-root check succeeds. The remaining source guards need no algebraic assumptions. -/
theorem ristretto_decompress_step2_rep (s : FieldElement51) (hs : s.Bounded 51)
    (accepted : (RistrettoPoint.decompressStep2 s).1 = true) :
    ∃ P : twoE, ExtendedRep (RistrettoPoint.decompressStep2 s).2.2.2.point P.val := by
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
  have xSquare := field51_conditionalNegate_square xRaw (widen xRawLaw.1)
    (FieldElement51.is_negative xRaw)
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
  change root.1 = true at accepted
  have inverse := field51_invsqrt_success argument (widen argumentLaw.1) accepted
  change (fieldToField I)^2 * fieldToField argument = 1 at inverse
  rw [argumentLaw.2, u2sqLaw.2] at inverse
  have xValue : (fieldToField x)^2 =
      (2 * fieldToField s * (fieldToField I * fieldToField u2))^2 := by
    rw [xSquare, xRawLaw.2, twiceLaw, dxLaw.2]
    ring
  have yValue : fieldToField y =
      fieldToField u1 * (fieldToField I * (fieldToField I * fieldToField u2) *
        fieldToField v) := by
    rw [yLaw.2, dyLaw.2, dxVLaw.2, dxLaw.2]
    ring
  have onCurve : Ed25519.a * (fieldToField x)^2 + (fieldToField y)^2 =
      1 + Ed25519.d * (fieldToField x)^2 * (fieldToField y)^2 := by
    rw [xValue, yValue]
    apply ristretto_decompress_geometry Ed25519.a Ed25519.d
      (fieldToField s) (fieldToField I) (fieldToField u1) (fieldToField u2) (fieldToField v)
    · rfl
    · rw [u1Value]; change _ = 1 + (-1 : CurveField) * (fieldToField s)^2; ring
    · rw [u2Value]; change _ = 1 - (-1 : CurveField) * (fieldToField s)^2; ring
    · rw [vValue]; change _ = (-1 : CurveField) * Ed25519.d * _ - _; ring
    · exact inverse
  let P : Point Ed25519 := ⟨fieldToField x, fieldToField y, onCurve⟩
  have inTwoE : P ∈ twoE := by
    apply mem_twoE_of_isSquare
    change IsSquare (1 - (fieldToField y)^2)
    rw [yValue]
    exact ristretto_decompress_square (fieldToField s) (fieldToField I)
      (fieldToField u1) (fieldToField u2) (fieldToField v) u1Value u2Value inverse
  refine ⟨⟨P, inTwoE⟩, ?_⟩
  change ExtendedRep ⟨x, y, one, t⟩ P
  refine ⟨⟨widen xBound, widen yLaw.1, widen field51_one.1, widen tLaw.1⟩, ?_, ?_, ?_, ?_⟩
  · exact field51_one.2 ▸ one_ne_zero
  · simp only [P, one, field51_one.2, mul_one]
  · simp only [P, one, field51_one.2, mul_one]
  · simp only [P, one, t, field51_one.2, mul_one, tLaw.2]

/-- Successful direct decompression supplies a valid mathematical Ristretto class. -/
theorem ristretto_decompress_rep (bytes : Vector UInt8 32) (a : RistrettoPoint)
    (decoded : RistrettoPoint.decompress bytes = some a) :
    ∃ g : RistrettoGroup, RistrettoRep a g := by
  unfold RistrettoPoint.decompress RistrettoPoint.decompressStep1 at decoded
  dsimp only at decoded
  split at decoded
  · contradiction
  · split at decoded
    · contradiction
    · rename_i checks
      have accepted : (RistrettoPoint.decompressStep2 (FieldElement51.from_bytes bytes)).1 =
          true := by
        have conditions := checks
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at conditions
        exact conditions.1.1
      obtain ⟨P, represented⟩ := ristretto_decompress_step2_rep
        (FieldElement51.from_bytes bytes) (field51_from_bytes_bounded bytes) accepted
      have same : (RistrettoPoint.decompressStep2 (FieldElement51.from_bytes bytes)).2.2.2 = a :=
        Option.some.inj decoded
      exact ⟨mk P, P, same ▸ represented, rfl⟩

end Solanalib.Math.Curve25519Dalek
