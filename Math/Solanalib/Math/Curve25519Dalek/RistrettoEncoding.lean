import Solanalib.Math.Curve25519Dalek.RistrettoEncodingOps
import Solanalib.Math.Curve25519Dalek.RistrettoEncodingGeometry
import Solanalib.Math.Curve25519Dalek.FieldSqrtComplete

/-!
# Direct Ristretto encoding

Source field operations are connected to the existing affine encoding geometry. The
proof includes a zero inverse-root argument and every torsion representative; it does
not require the represented point to be nonzero.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards curve25519_dalek.math

namespace RistrettoEncoding

attribute [local irreducible] FieldElement51.mul FieldElement51.square FieldElement51.add
  FieldElement51.sub FieldElement51.negate FieldElement51.invsqrt fieldToField
  encodedField argument compress_invsqrt

/-- The selected source rotation constant is the existing mathematical constant. -/
theorem magic_value : fieldToField Constants.INVSQRT_A_MINUS_D = invsqrt_a_minus_d := by
  decide +kernel

private theorem formula_zero (X Y Z T magic : CurveField) :
    formula X Y Z T 0 magic = 0 := by
  simp [formula, abs_edwards, is_negative]

private theorem formula_scaled (P : Point Ed25519) (Z I : CurveField)
    (sourceRoot : I^2 * (Z^6 * (compress_u1 P * compress_u2 P^2)) = 1)
    (pureRoot : compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2) = 1) :
    formula (P.x * Z) (P.y * Z) Z (P.x * P.y * Z) I invsqrt_a_minus_d =
      compress_s P := by
  have pu1 : (Z + P.y * Z) * (Z - P.y * Z) = Z^2 * compress_u1 P := by
    unfold compress_u1
    ring
  have pu2 : P.x * Z * (P.y * Z) = Z^2 * compress_u2 P := by
    unfold compress_u2
    ring
  let zi := (I * (Z^2 * compress_u1 P)) *
    ((I * (Z^2 * compress_u2 P)) * (P.x * P.y * Z))
  have ziZ : zi * Z = 1 := by
    dsimp only [zi]
    unfold compress_u2 at sourceRoot ⊢
    linear_combination sourceRoot
  have tzi : (P.x * P.y * Z) * zi = P.x * P.y := by
    linear_combination P.x * P.y * ziZ
  have pzi := compress_z_inv_eq_one P pureRoot
  have rot : is_negative ((P.x * P.y * Z) * zi) = compress_rotate P := by
    rw [tzi, compress_rotate, pzi, mul_one]
  have xscale : (if compress_rotate P then P.y * Z * sqrt_m1 else P.x * Z) =
      Z * compress_x_prime P := by
    unfold compress_x_prime
    split_ifs <;> ring
  have yscale : (if compress_rotate P then P.x * Z * sqrt_m1 else P.y * Z) =
      Z * compress_y_prime P := by
    unfold compress_y_prime
    split_ifs <;> ring
  have xzi : Z * compress_x_prime P * zi = compress_x_prime P := by
    linear_combination compress_x_prime P * ziZ
  have signed : (if is_negative (compress_x_prime P) then -(Z * compress_y_prime P)
      else Z * compress_y_prime P) = Z * compress_y_final P := by
    unfold compress_y_final
    rw [pzi, mul_one]
    split_ifs <;> ring
  let coefficient := if compress_rotate P then compress_u1 P * invsqrt_a_minus_d
    else compress_u2 P
  have denominator : (if compress_rotate P then I * (Z^2 * compress_u1 P) * invsqrt_a_minus_d
      else I * (Z^2 * compress_u2 P)) = I * Z^2 * coefficient := by
    dsimp only [coefficient]
    split_ifs <;> ring
  have pureDen : compress_den_inv P = compress_invsqrt P * coefficient := by
    unfold compress_den_inv compress_den1 compress_den2
    dsimp only [coefficient]
    split_ifs <;> ring
  have square : I^2 * Z^6 = compress_invsqrt P^2 := by
    have arg_ne := right_ne_zero_of_mul_eq_one pureRoot
    apply mul_right_cancel₀ arg_ne
    linear_combination sourceRoot - pureRoot
  unfold formula
  dsimp only
  rw [pu1, pu2]
  change abs_edwards ((if is_negative ((P.x * P.y * Z) * zi) then
      I * (Z^2 * compress_u1 P) * invsqrt_a_minus_d else I * (Z^2 * compress_u2 P)) *
    (Z - (if is_negative ((if is_negative ((P.x * P.y * Z) * zi) then
      P.y * Z * sqrt_m1 else P.x * Z) * zi) then
      -(if is_negative ((P.x * P.y * Z) * zi) then P.x * Z * sqrt_m1 else P.y * Z)
    else if is_negative ((P.x * P.y * Z) * zi) then P.x * Z * sqrt_m1 else P.y * Z))) = _
  rw [rot, xscale, yscale, xzi, signed, denominator, compress_s, pureDen]
  apply abs_edwards_eq_of_sq_eq
  calc
    (I * Z^2 * coefficient * (Z - Z * compress_y_final P))^2 =
        (I^2 * Z^6) * (coefficient * (1 - compress_y_final P))^2 := by ring
    _ = (compress_invsqrt P * coefficient * (1 - compress_y_final P))^2 := by
      rw [square]
      ring

/-- The final source field element is exactly the existing affine encoding scalar. -/
theorem encodedField_rep {a : RistrettoPoint} (P : twoE) (rep : ExtendedRep a.point P.val) :
    fieldToField (encodedField a) = compress_s P.val := by
  have argLaw := argument_value a rep.bounded
  have encodingLaw := encodedField_value a rep.bounded
  let Z := fieldToField a.point.Z
  let I := fieldToField (FieldElement51.invsqrt (argument a)).2
  have argValue : fieldToField (argument a) =
      Z^6 * (compress_u1 P.val * compress_u2 P.val^2) := by
    rw [argLaw.2, rep.x_eq, rep.y_eq]
    unfold compress_u1 compress_u2
    dsimp only [Z]
    ring
  rw [encodingLaw.2, rep.x_eq, rep.y_eq, rep.t_eq, magic_value]
  by_cases zero : fieldToField (argument a) = 0
  · have rootZero := field51_invsqrt_zero (argument a)
      (field51_bounded_mono argLaw.1 (by decide)) zero
    rw [rootZero, formula_zero]
    symm
    apply compress_s_eq_zero_of_arg_eq_zero
    rw [argValue, mul_eq_zero] at zero
    exact zero.resolve_left (pow_ne_zero 6 rep.z_ne)
  · have squareArg : IsSquare (compress_u1 P.val * compress_u2 P.val^2) := by
      have first : IsSquare (compress_u1 P.val) := by
        convert isSquare_of_mem_twoE P using 1
        unfold compress_u1
        ring
      exact first.mul ⟨compress_u2 P.val, sq _⟩
    have sourceSquare : IsSquare (fieldToField (argument a)) := by
      rw [argValue]
      exact (show IsSquare (Z^6) from ⟨Z^3, by ring⟩).mul squareArg
    have sourceRoot := field51_invsqrt_success (argument a)
      (field51_bounded_mono argLaw.1 (by decide))
      (field51_invsqrt_complete (argument a)
        (field51_bounded_mono argLaw.1 (by decide)) zero sourceSquare)
    rw [argValue] at sourceRoot
    have pureNonzero : compress_u1 P.val * compress_u2 P.val^2 ≠ 0 := by
      intro eq
      exact zero (by rw [argValue, eq, mul_zero])
    apply formula_scaled P.val Z I sourceRoot
    simpa only [compress_invsqrt] using inv_sqrt_checked_sq_mul _ squareArg pureNonzero

end RistrettoEncoding

attribute [local irreducible] FieldElement51.mul FieldElement51.square FieldElement51.add
  FieldElement51.sub FieldElement51.negate FieldElement51.invsqrt fieldToField
  RistrettoEncoding.encodedField RistrettoEncoding.argument

/-- Direct source compression returns the canonical byte encoding of its affine scalar. -/
theorem ristretto_compress_value {a : RistrettoPoint} (P : twoE)
    (rep : ExtendedRep a.point P.val) :
    bytesNat a.compress = (compress_s P.val).val := by
  rw [RistrettoEncoding.compress_eq_as_bytes,
    field51_as_bytes_value _
      (field51_bounded_mono (RistrettoEncoding.encodedField_value a rep.bounded).1 (by decide))]
  simpa only [fieldToField, ZMod.val_natCast] using
    congrArg ZMod.val (RistrettoEncoding.encodedField_rep P rep)

/-- The direct compressed bytes identify zero precisely at the Ristretto group identity. -/
theorem ristretto_compress_eq_zero_iff {a : RistrettoPoint} {g : RistrettoGroup}
    (valid : RistrettoRep a g) : a.compress = Vector.replicate 32 (0 : UInt8) ↔ g = 0 := by
  obtain ⟨P, rep, rfl⟩ := valid
  rw [← bytesNat_injective.eq_iff, ristretto_compress_value P rep]
  rw [show bytesNat (Vector.replicate 32 (0 : UInt8)) = 0 from by decide +kernel,
    ZMod.val_eq_zero, compress_s_eq_zero_iff]

end Solanalib.Math.Curve25519Dalek
