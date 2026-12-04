import Solanalib.Math.Curve25519Dalek.FieldEncoding

/-!
# Direct field byte decoding

The existing bit-slicing and eight-byte window proofs connect the five overlapping source
loads to the low 255 bits. Parsing deliberately does not impose a canonical-encoding guard.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

private theorem limb_slicing (B : Nat) :
    B % 2^51
    + 2^51 * ((B / 2^51) % 2^51)
    + 2^102 * ((B / 2^102) % 2^51)
    + 2^153 * ((B / 2^153) % 2^51)
    + 2^204 * ((B / 2^204) % 2^51)
    = B % 2^255 := by
  have d0 := Nat.div_add_mod B (2^51)
  have d1 := Nat.div_add_mod (B / 2^51) (2^51)
  have d2 := Nat.div_add_mod (B / 2^102) (2^51)
  have d3 := Nat.div_add_mod (B / 2^153) (2^51)
  have d4 := Nat.div_add_mod (B / 2^204) (2^51)
  have dB := Nat.div_add_mod B (2^255)
  have hpow : (2 : Nat)^255 = 2^51 * (2^51 * (2^51 * (2^51 * 2^51))) := by norm_num
  have hdd : ∀ a b, a + 51 = b → B / 2^a / 2^51 = B / 2^b := fun a b h => by
    rw [Nat.div_div_eq_div_mul, ← pow_add, h]
  have hd1 := hdd 51 102 rfl
  have hd2 := hdd 102 153 rfl
  have hd3 := hdd 153 204 rfl
  have hd4 := hdd 204 255 rfl
  omega

private theorem load8_as_slice (bytes : Vector UInt8 32) (i : Nat) (hi : i + 8 ≤ 32) :
    FieldElement51.load8 bytes i = (bytesNat bytes / 2^(8 * i)) % 2^64 :=
  scalar52_load8_slice bytes i hi

private lemma limb_eq_aux (B k s : Nat) (hs : s + 51 ≤ 64) :
    (B / 2^k) % 2^64 / 2^s % 2^51 = B / 2^(k + s) % 2^51 := by
  rw [show (64 : Nat) = s + (64 - s) from by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- The direct parser always returns five 51-bit limbs. -/
theorem field51_from_bytes_bounded (bytes : Vector UInt8 32) :
    (FieldElement51.from_bytes bytes).Bounded 51 := by
  apply field51_ofLimbs_bounded 51 <;> exact Nat.mod_lt _ (by decide)

/-- The direct parser preserves precisely the low 255 input bits. -/
theorem field51_from_bytes_value (bytes : Vector UInt8 32) :
    Field51_as_Nat (FieldElement51.from_bytes bytes) = bytesNat bytes % 2^255 := by
  simp only [FieldElement51.from_bytes, field51_ofLimbs_value, FieldElement51.low]
  rw [load8_as_slice bytes 0 (by decide), load8_as_slice bytes 6 (by decide),
    load8_as_slice bytes 12 (by decide), load8_as_slice bytes 19 (by decide),
    load8_as_slice bytes 24 (by decide)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^51 ∣ 2^64),
    limb_eq_aux _ 48 3 (by decide), limb_eq_aux _ 96 6 (by decide),
    limb_eq_aux _ 152 1 (by decide), limb_eq_aux _ 192 12 (by decide)]
  exact limb_slicing (bytesNat bytes)

/-- Serialization after parsing normalizes the low 255 input bits modulo the field prime. -/
theorem field51_from_bytes_as_bytes (bytes : Vector UInt8 32) :
    bytesNat (FieldElement51.as_bytes (FieldElement51.from_bytes bytes)) =
      bytesNat bytes % 2^255 % p := by
  rw [field51_as_bytes_value _
    (field51_bounded_mono (field51_from_bytes_bounded bytes) (by decide)),
    field51_from_bytes_value]

end Solanalib.Math.Curve25519Dalek
