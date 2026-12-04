import Solanalib.Math.Curve25519Dalek.FieldArithmetic

/-!
# Serial field product carry chain

This is the pure counterpart of the product, carry-propagation and final-reduction
arguments in the existing `FieldElement51/Mul.lean` and `Pow2K.lean` proofs.
The tighter last coefficient bound is essential: its carry is multiplied by 19 in a word.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

private theorem carry_bound (value : Nat) (bounded : value < 78 * 2^108) :
    value >>> 51 < 2^64 := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem carry_sum_bound (coefficient previous : Nat)
    (hc : coefficient < 77 * 2^108) (hp : previous < 78 * 2^108) :
    coefficient + (previous >>> 51) < 78 * 2^108 := by
  have := carry_bound previous hp
  omega

private theorem carry_last_bound (coefficient previous : Nat)
    (hc : coefficient < 5 * 2^108) (hp : previous < 78 * 2^108) :
    coefficient + (previous >>> 51) < 6 * 2^108 := by
  have := carry_bound previous hp
  omega

private theorem fold_bound (first last : Nat) (hl : last < 6 * 2^108) :
    FieldElement51.low first + (last >>> 51) * 19 < 2^64 := by
  simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow]
  omega

private theorem second_bound (second folded : Nat) (hf : folded < 2^64) :
    FieldElement51.low second + (folded >>> 51) < 2^52 := by
  simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow]
  omega

/-- The actual source carry chain preserves the folded product modulo `p` and returns
52-bit limbs. Both multiplication and specialized squaring satisfy these coefficient bounds. -/
theorem field51_carry_product_value (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 77 * 2^108) (h1 : c1 < 77 * 2^108)
    (h2 : c2 < 77 * 2^108) (h3 : c3 < 77 * 2^108) (h4 : c4 < 5 * 2^108) :
    (FieldElement51.carryProduct c0 c1 c2 c3 c4).Bounded 52 ∧
      fieldToField (FieldElement51.carryProduct c0 c1 c2 c3 c4) =
        ((c0 + 2^51 * c1 + 2^102 * c2 + 2^153 * c3 + 2^204 * c4 : Nat) :
          Edwards.CurveField) := by
  let d1 := c1 + (c0 >>> 51)
  let d2 := c2 + (d1 >>> 51)
  let d3 := c3 + (d2 >>> 51)
  let d4 := c4 + (d3 >>> 51)
  let folded := FieldElement51.low c0 + (d4 >>> 51) * 19
  have b0 : c0 < 78 * 2^108 := by omega
  have b1 : d1 < 78 * 2^108 := carry_sum_bound c1 c0 h1 b0
  have b2 : d2 < 78 * 2^108 := carry_sum_bound c2 d1 h2 b1
  have b3 : d3 < 78 * 2^108 := carry_sum_bound c3 d2 h3 b2
  have b4 : d4 < 6 * 2^108 := carry_last_bound c4 d3 h4 b3
  have bf : folded < 2^64 := fold_bound c0 d4 b4
  have bs : FieldElement51.low d1 + (folded >>> 51) < 2^52 := second_bound d1 folded bf
  have source : FieldElement51.carryProduct c0 c1 c2 c3 c4 =
      FieldElement51.ofLimbs (FieldElement51.low folded)
        (FieldElement51.low d1 + (folded >>> 51))
        (FieldElement51.low d2) (FieldElement51.low d3) (FieldElement51.low d4) := by
    unfold FieldElement51.carryProduct
    rw [field51_wide_eq c0 (by omega), field51_wide_eq c1 (by omega),
      field51_wide_eq c2 (by omega), field51_wide_eq c3 (by omega),
      field51_wide_eq c4 (by omega)]
    dsimp only
    rw [field51_word_eq (c0 >>> 51) (carry_bound c0 b0)]
    rw [field51_wide_eq d1 (by omega)]
    rw [field51_word_eq (d1 >>> 51) (carry_bound d1 b1)]
    rw [field51_wide_eq d2 (by omega)]
    rw [field51_word_eq (d2 >>> 51) (carry_bound d2 b2)]
    rw [field51_wide_eq d3 (by omega)]
    rw [field51_word_eq (d3 >>> 51) (carry_bound d3 b3)]
    rw [field51_wide_eq d4 (by omega)]
    rw [field51_word_eq (d4 >>> 51) (carry_bound d4 (by omega))]
    simp only [field51_low_word]
    rw [field51_word_eq folded bf]
    rw [field51_word_eq (FieldElement51.low d1 + (folded >>> 51)) (by omega)]
  rw [source]
  constructor
  · apply field51_ofLimbs_bounded 52
    · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2^51)) (by decide : 2^51 < 2^52)
    · exact bs
    · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2^51)) (by decide : 2^51 < 2^52)
    · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2^51)) (by decide : 2^51 < 2^52)
    · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2^51)) (by decide : 2^51 < 2^52)
  · have accounting :
        Field51_as_Nat (FieldElement51.ofLimbs (FieldElement51.low folded)
          (FieldElement51.low d1 + (folded >>> 51))
          (FieldElement51.low d2) (FieldElement51.low d3) (FieldElement51.low d4)) +
          p * (d4 >>> 51) = c0 + 2^51 * c1 + 2^102 * c2 + 2^153 * c3 + 2^204 * c4 := by
      rw [field51_ofLimbs_value]
      simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow, p]
      dsimp only [folded, d4, d3, d2, d1, FieldElement51.low]
      simp only [Nat.shiftRight_eq_div_pow]
      omega
    have cast := congrArg (fun n : Nat => (n : Edwards.CurveField)) accounting
    simpa only [fieldToField, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero] using cast

end Solanalib.Math.Curve25519Dalek
