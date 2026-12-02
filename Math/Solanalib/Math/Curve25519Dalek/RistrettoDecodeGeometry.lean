import Solanalib.Math.Curve25519Dalek.RistrettoBridge

/-!
# Ristretto decoding geometry

The existing pure decompression identity is retained with the certified Edwards field.
The additional square witness connects the decoded point to the existing subgroup `2E`.
-/

namespace Solanalib.Math.Curve25519Dalek

open Edwards

/-- Algebraic helper for Ed25519 point decompression.
    Proves that the recovered (x, y) satisfy the Edwards curve equation. -/
theorem ristretto_decompress_geometry {F : Type*} [Field F] (a d s I u1 u2 v : F)
    (ha : a = -1)
    (hu1 : u1 = 1 + a * s^2)
    (hu2 : u2 = 1 - a * s^2)
    (hv : v = a * d * u1^2 - u2^2)
    (hI : I^2 * (v * u2^2) = 1) :
    let x := 2 * s * (I * u2)
    let y := u1 * (I * (I * u2) * v)
    a * x^2 + y^2 = 1 + d * x^2 * y^2 := by
  intro x y
  have h_inv : I^2 = (v * u2^2)⁻¹ := eq_inv_of_mul_eq_one_left hI
  dsimp only [x, y]; simp only [pow_two]; ring_nf
  rw [show I^4 = (I^2)^2 by ring, show I^6 = (I^2)^3 by ring, h_inv]
  have h_denom_nz : (v * u2^2) ≠ 0 := right_ne_zero_of_mul_eq_one hI
  apply mul_left_cancel₀ (pow_ne_zero 3 h_denom_nz)
  simp only [mul_add, mul_one, inv_pow]
  have h1 : (v * u2^2)^3 * (v * u2^2)⁻¹ = (v * u2^2)^2 := by
    rw [show (v * u2^2)^3 = (v * u2^2)^2 * (v * u2^2) from by ring,
      mul_assoc, mul_inv_cancel₀ h_denom_nz, mul_one]
  have h2 : (v * u2^2)^3 * ((v * u2^2)^2)⁻¹ = v * u2^2 := by
    rw [show (v * u2^2)^3 = v * u2^2 * (v * u2^2)^2 from by ring,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h_denom_nz), mul_one]
  have h3 : (v * u2^2)^3 * ((v * u2^2)^3)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 3 h_denom_nz)
  rw [show (v * u2^2)^3 * (a * s^2 * (v * u2^2)⁻¹ * u2^2 * 4) =
        a * s^2 * u2^2 * 4 * ((v * u2^2)^3 * (v * u2^2)⁻¹) from by ring,
      show (v * u2^2)^3 * (((v * u2^2)^2)⁻¹ * u2^2 * u1^2 * v^2) =
        u2^2 * u1^2 * v^2 * ((v * u2^2)^3 * ((v * u2^2)^2)⁻¹) from by ring,
      show (v * u2^2)^3 * (s^2 * ((v * u2^2)^3)⁻¹ * u2^4 * u1^2 * v^2 * d * 4) =
        s^2 * u2^4 * u1^2 * v^2 * d * 4 *
          ((v * u2^2)^3 * ((v * u2^2)^3)⁻¹) from by ring,
      h1, h2, h3, mul_one]
  rw [hv, hu1, hu2, ha]
  ring

/-- A successful inverse root also supplies the square witnessing membership in `2E`. -/
theorem ristretto_decompress_square (s I u1 u2 v : CurveField)
    (hu1 : u1 = 1 - s^2) (hu2 : u2 = 1 + s^2)
    (hI : I^2 * (v * u2^2) = 1) :
    IsSquare (1 - (u1 * (I * (I * u2) * v))^2) := by
  let D := I * (I * u2) * v
  have inverse : D * u2 = 1 := by
    dsimp only [D]
    linear_combination hI
  refine ⟨2 * s * D, ?_⟩
  change 1 - (u1 * D)^2 = (2 * s * D) * (2 * s * D)
  calc
    1 - (u1 * D)^2 = (D * u2)^2 - (u1 * D)^2 := by rw [inverse, one_pow]
    _ = (2 * s * D) * (2 * s * D) := by rw [hu1, hu2]; ring

end Solanalib.Math.Curve25519Dalek
