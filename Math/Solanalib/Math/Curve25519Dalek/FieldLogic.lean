import Solanalib.Math.Curve25519Dalek.FieldDecoding
import Solanalib.Specs.Curve25519Dalek.Field

/-!
# Field comparisons, constants and conditional negation

Canonical byte equality and parity adapt the existing `CtEq` and `IsNegative` proofs.
The constants are connected to the same certified coordinate field used by the group proofs.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek
open curve25519_dalek.math

/-- The selected source curve parameter is the existing mathematical constant. -/
theorem field51_edwards_d : Constants.EDWARDS_D.Bounded 51 ∧
    fieldToField Constants.EDWARDS_D = (d : Edwards.CurveField) := by
  constructor
  · intro i; fin_cases i <;> decide
  · decide +kernel

/-- The source doubled curve parameter agrees with field doubling. -/
theorem field51_edwards_d2 : Constants.EDWARDS_D2.Bounded 51 ∧
    fieldToField Constants.EDWARDS_D2 = 2 * (d : Edwards.CurveField) := by
  constructor
  · intro i; fin_cases i <;> decide
  · decide +kernel

/-- The source square root of minus one is the existing mathematical constant. -/
theorem field51_sqrt_m1 : Constants.SQRT_M1.Bounded 51 ∧
    fieldToField Constants.SQRT_M1 = sqrt_m1 := by
  constructor
  · intro i; fin_cases i <;> decide
  · decide +kernel

/-- Source field equality returns true exactly when the coordinate field values agree. -/
theorem field51_ct_eq_value (a b : FieldElement51)
    (ha : a.Bounded 64) (hb : b.Bounded 64) :
    FieldElement51.ct_eq a b = true ↔ fieldToField a = fieldToField b := by
  simp only [FieldElement51.ct_eq, beq_iff_eq, field51_as_bytes_eq_iff a b ha hb]

/-- The entire source comparison Boolean agrees with the mathematical equality decision. -/
theorem field51_ct_eq_decide (a b : FieldElement51)
    (ha : a.Bounded 64) (hb : b.Bounded 64) :
    FieldElement51.ct_eq a b = decide (fieldToField a = fieldToField b) := by
  apply Bool.eq_iff_iff.mpr
  rw [field51_ct_eq_value a b ha hb, decide_eq_true_eq]

/-- The parity of a 32-byte little-endian integer is the parity of its first byte. -/
theorem bytesNat_mod_two (bytes : Vector UInt8 32) :
    bytesNat bytes % 2 = (bytes[0]'(by decide)).toNat % 2 := by
  rw [bytesNat_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.add_mod, Nat.mul_mod, getElem!_pos, Vector.getElem_toArray]

/-- Source negativity agrees with the existing parity definition on the field residue. -/
theorem field51_is_negative_value (a : FieldElement51) (ha : a.Bounded 64) :
    FieldElement51.is_negative a = is_negative (fieldToField a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [FieldElement51.is_negative, is_negative, beq_iff_eq,
    ← UInt8.toNat_inj, UInt8.toNat_and, show (1 : UInt8).toNat = 1 from rfl,
    Nat.and_one_is_mod]
  rw [← bytesNat_mod_two, field51_as_bytes_value a ha]
  rfl

/-- Source zero testing returns true exactly at the zero field value. -/
theorem field51_is_zero_value (a : FieldElement51) (ha : a.Bounded 64) :
    FieldElement51.is_zero a = true ↔ fieldToField a = 0 := by
  simp only [FieldElement51.is_zero, beq_iff_eq, ← bytesNat_injective.eq_iff]
  rw [field51_as_bytes_value a ha, show bytesNat (Vector.replicate 32 (0 : UInt8)) = 0
    from by decide +kernel]
  simpa only [fieldToField, Nat.dvd_iff_mod_eq_zero] using
    (ZMod.natCast_eq_zero_iff (Field51_as_Nat a) p).symm

/-- The source Boolean selection preserves any common limb bound. -/
theorem field51_select_bounded (a b : FieldElement51) (choice : Bool) {bits : Nat}
    (ha : a.Bounded bits) (hb : b.Bounded bits) :
    (FieldElement51.conditionalSelect a b choice).Bounded bits := by
  cases choice <;> assumption

/-- Interpret the selected source value in the coordinate field. -/
theorem field51_select_value (a b : FieldElement51) (choice : Bool) :
    fieldToField (FieldElement51.conditionalSelect a b choice) =
      if choice then fieldToField b else fieldToField a := by
  cases choice <;> rfl

/-- Conditional source negation has its expected value and preserves a 54-bit bound. -/
theorem field51_conditionalNegate_value (a : FieldElement51) (ha : a.Bounded 54)
    (choice : Bool) :
    (FieldElement51.conditionalNegate a choice).Bounded 54 ∧
      fieldToField (FieldElement51.conditionalNegate a choice) =
        if choice then -fieldToField a else fieldToField a := by
  cases choice
  · exact ⟨ha, rfl⟩
  · have law := field51_negate_value a ha
    exact ⟨field51_bounded_mono law.1 (by decide), law.2⟩

/-- Conditional negation preserves the field square, whichever valid source choice is used. -/
theorem field51_conditionalNegate_square (a : FieldElement51) (ha : a.Bounded 54)
    (choice : Bool) :
    (fieldToField (FieldElement51.conditionalNegate a choice))^2 = (fieldToField a)^2 := by
  rw [(field51_conditionalNegate_value a ha choice).2]
  cases choice <;> simp

/-- A 52-bit input keeps its tighter bound through conditional source negation. -/
theorem field51_conditionalNegate_bounded (a : FieldElement51) (ha : a.Bounded 52)
    (choice : Bool) : (FieldElement51.conditionalNegate a choice).Bounded 52 := by
  cases choice
  · exact ha
  · exact (field51_negate_value a (field51_bounded_mono ha (by decide))).1

/-- Selecting the sign from the canonical source parity implements the existing absolute value. -/
theorem field51_abs_value (a : FieldElement51) (ha : a.Bounded 54) :
    fieldToField (FieldElement51.conditionalNegate a (FieldElement51.is_negative a)) =
      abs_edwards (fieldToField a) := by
  rw [(field51_conditionalNegate_value a ha _).2,
    field51_is_negative_value a (field51_bounded_mono ha (by decide))]
  rfl

end Solanalib.Math.Curve25519Dalek
