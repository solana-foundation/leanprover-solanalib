import Solanalib.Math.Curve25519Dalek.FieldBridge

/-!
# Direct field arithmetic correctness

The limb bounds, padded subtraction and product carry arguments adapt the existing
Dalek operation proofs to the direct pure functions. The source word truncations are
retained; each theorem proves that the relevant intermediate operations are in range.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

/-- In-range source accumulation is unchanged by truncation to `u128`. -/
theorem field51_wide_eq (value : Nat) (bounded : value < 2^128) :
    FieldElement51.wide value = value := Nat.mod_eq_of_lt bounded

/-- Masking the low 51 bits commutes with the source cast to `u64`. -/
theorem field51_low_word (value : Nat) :
    FieldElement51.low (FieldElement51.word value) = FieldElement51.low value := by
  exact Nat.mod_mod_of_dvd value (by decide : 2^51 ∣ 2^64)

/-- The source zero is a valid field representation. -/
theorem field51_zero :
    FieldElement51.ZERO.Bounded 51 ∧ fieldToField FieldElement51.ZERO = 0 := by
  constructor
  · exact field51_ofLimbs_bounded 51 _ _ _ _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · norm_num [fieldToField, FieldElement51.ZERO, field51_ofLimbs_value]

/-- The source one is a valid field representation. -/
theorem field51_one :
    FieldElement51.ONE.Bounded 51 ∧ fieldToField FieldElement51.ONE = 1 := by
  constructor
  · exact field51_ofLimbs_bounded 51 _ _ _ _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · norm_num [fieldToField, FieldElement51.ONE, field51_ofLimbs_value]

/-- No source addition wraps when the input limb bound is at most 63 bits. -/
theorem field51_add_limb (a b : FieldElement51) {bits : Nat}
    (ha : a.Bounded bits) (hb : b.Bounded bits) (width : bits ≤ 63) (i : Fin 5) :
    (FieldElement51.add a b).limbs[i] = a.limbs[i] + b.limbs[i] := by
  have a64 := field51_bounded_mono ha width i
  have b64 := field51_bounded_mono hb width i
  simp only [Fin.getElem_fin, FieldElement51.add, Vector.getElem_zipWith]
  exact field51_word_eq (a.limbs[i] + b.limbs[i]) (by omega)

/-- Source addition grows the limb bound by one bit. -/
theorem field51_add_bounded (a b : FieldElement51) {bits : Nat}
    (ha : a.Bounded bits) (hb : b.Bounded bits) (width : bits ≤ 63) :
    (FieldElement51.add a b).Bounded (bits + 1) := by
  intro i
  rw [field51_add_limb a b ha hb width, Nat.pow_succ]
  have := ha i
  have := hb i
  omega

/-- Direct limb addition represents field addition. -/
theorem field51_add_value (a b : FieldElement51)
    (ha : a.Bounded 63) (hb : b.Bounded 63) :
    fieldToField (FieldElement51.add a b) = fieldToField a + fieldToField b := by
  have accounting : Field51_as_Nat (FieldElement51.add a b) =
      Field51_as_Nat a + Field51_as_Nat b := by
    simp only [Field51_as_Nat, field51_add_limb a b ha hb (by decide),
      Nat.mul_add, Finset.sum_add_distrib]
  simp only [fieldToField, accounting, Nat.cast_add]

private theorem padded_sub_limb (a b padding : Nat) (ha : a < 2^63)
    (hb : b < 2^54) (lower : 2^54 ≤ padding) (upper : padding < 2^56) :
    FieldElement51.paddedSub a b padding < 2^64 ∧
      FieldElement51.paddedSub a b padding + b = a + padding := by
  have noUnderflow : b ≤ a + padding := by omega
  have valueBound : a + padding - b < 2^64 := by omega
  unfold FieldElement51.paddedSub
  rw [field51_word_eq (a + padding) (by omega), field51_word_eq b (by omega)]
  rw [show a + padding + 2^64 - b = (a + padding - b) + 2^64 by omega]
  simp only [FieldElement51.word, Nat.add_mod_right, Nat.mod_eq_of_lt valueBound]
  exact ⟨valueBound, Nat.sub_add_cancel noUnderflow⟩

/-- Source padded subtraction is weakly reduced and represents field subtraction. -/
theorem field51_sub_value (a b : FieldElement51)
    (ha : a.Bounded 63) (hb : b.Bounded 54) :
    (FieldElement51.sub a b).Bounded 52 ∧
      fieldToField (FieldElement51.sub a b) = fieldToField a - fieldToField b := by
  have h0 := padded_sub_limb (a.limbs[0]'(by decide)) (b.limbs[0]'(by decide))
    36028797018963664 (ha 0) (hb 0) (by decide) (by decide)
  have h1 := padded_sub_limb (a.limbs[1]'(by decide)) (b.limbs[1]'(by decide))
    36028797018963952 (ha 1) (hb 1) (by decide) (by decide)
  have h2 := padded_sub_limb (a.limbs[2]'(by decide)) (b.limbs[2]'(by decide))
    36028797018963952 (ha 2) (hb 2) (by decide) (by decide)
  have h3 := padded_sub_limb (a.limbs[3]'(by decide)) (b.limbs[3]'(by decide))
    36028797018963952 (ha 3) (hb 3) (by decide) (by decide)
  have h4 := padded_sub_limb (a.limbs[4]'(by decide)) (b.limbs[4]'(by decide))
    36028797018963952 (ha 4) (hb 4) (by decide) (by decide)
  let raw := FieldElement51.ofLimbs
    (FieldElement51.paddedSub (a.limbs[0]'(by decide)) (b.limbs[0]'(by decide))
      36028797018963664)
    (FieldElement51.paddedSub (a.limbs[1]'(by decide)) (b.limbs[1]'(by decide))
      36028797018963952)
    (FieldElement51.paddedSub (a.limbs[2]'(by decide)) (b.limbs[2]'(by decide))
      36028797018963952)
    (FieldElement51.paddedSub (a.limbs[3]'(by decide)) (b.limbs[3]'(by decide))
      36028797018963952)
    (FieldElement51.paddedSub (a.limbs[4]'(by decide)) (b.limbs[4]'(by decide))
      36028797018963952)
  have rawBound : raw.Bounded 64 :=
    field51_ofLimbs_bounded 64 _ _ _ _ _ h0.1 h1.1 h2.1 h3.1 h4.1
  have accounting : Field51_as_Nat raw + Field51_as_Nat b = Field51_as_Nat a + 16 * p := by
    rw [show raw = _ from rfl, field51_ofLimbs_value, field51_value_eq,
      field51_value_eq]
    dsimp only [p]
    omega
  refine ⟨field51_reduce_bounded raw rawBound, ?_⟩
  change fieldToField (FieldElement51.reduce raw.limbs) = _
  rw [field51_reduce_value raw rawBound]
  have cast := congrArg (fun n : Nat => (n : Edwards.CurveField)) accounting
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at cast
  exact eq_sub_iff_add_eq.mpr cast

/-- The in-place source negation, functionalised as a replacement value, represents negation. -/
theorem field51_negate_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.negate a).Bounded 52 ∧
      fieldToField (FieldElement51.negate a) = -fieldToField a := by
  have law := field51_sub_value FieldElement51.ZERO a
    (field51_bounded_mono field51_zero.1 (by decide)) ha
  change (FieldElement51.negate a).Bounded 52 ∧
    fieldToField (FieldElement51.negate a) = fieldToField FieldElement51.ZERO -
      fieldToField a at law
  simpa only [field51_zero.2, zero_sub] using law

end Solanalib.Math.Curve25519Dalek
