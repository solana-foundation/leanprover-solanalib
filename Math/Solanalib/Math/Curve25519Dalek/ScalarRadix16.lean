import Solanalib.Specs.Curve25519Dalek.ScalarRadix16
import Solanalib.Math.Curve25519Dalek.ScalarReduction

/-!
# Correctness of direct radix-16 recoding

The nibble and carry invariants adapt the existing Dalek `Scalar::as_radix_16` proof.
They are proved for the direct functional source loop, including its signed-byte casts,
shifts and writes. Reconstruction needs only the source high-bit bound, rather than
canonicality modulo the scalar order.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 260

/-- The integer reconstructed from the source signed radix-16 digits. -/
def radix16Value (digits : Scalar.Radix16) : Int :=
  ∑ i : Fin 64, (digits[i.val]'i.isLt) * (16 : Int)^i.val

/-- The digit bounds sufficient for the source eight-entry lookup table. -/
def Radix16Digits (digits : Scalar.Radix16) : Prop :=
  ∀ i : Fin 64, -8 ≤ (digits[i.val]'i.isLt) ∧ (digits[i.val]'i.isLt) ≤ 8

/-- The stronger bounds documented by Dalek, including its unrecentered last digit. -/
def Radix16DigitsTight (digits : Scalar.Radix16) : Prop :=
  (∀ i : Fin 63, -8 ≤ (digits[i.val]'(by omega)) ∧ (digits[i.val]'(by omega)) < 8) ∧
    0 ≤ digits[63] ∧ digits[63] ≤ 8

private theorem signed_byte_value (x : Int) (lo : -128 ≤ x) (hi : x < 128) :
    Scalar.Radix16.signedByte x = x := by
  unfold Scalar.Radix16.signedByte
  omega

private theorem bot_half_value (byte : UInt8) :
    Scalar.Radix16.botHalf byte = (byte.toNat % 16 : Nat) := by
  rw [Scalar.Radix16.botHalf, Nat.shiftRight_zero,
    show byte.toNat &&& 15 = byte.toNat % 16 from
      Nat.and_two_pow_sub_one_eq_mod byte.toNat 4]
  exact signed_byte_value _ (by omega) (by omega)

private theorem top_half_value (byte : UInt8) :
    Scalar.Radix16.topHalf byte = (byte.toNat / 16 : Nat) := by
  rw [Scalar.Radix16.topHalf, Nat.shiftRight_eq_div_pow,
    show 2^4 = (16 : Nat) from rfl,
    show byte.toNat / 16 &&& 15 = byte.toNat / 16 % 16 from
      Nat.and_two_pow_sub_one_eq_mod (byte.toNat / 16) 4]
  have bound := UInt8.toNat_lt byte
  rw [Nat.mod_eq_of_lt (show byte.toNat / 16 < 16 by omega)]
  exact signed_byte_value _ (by omega) (by omega)

private theorem value_set (digits : Scalar.Radix16) (pos : Nat) (hp : pos < 64) (d : Int) :
    radix16Value (digits.set pos d hp) =
      radix16Value digits + (d - (digits[pos]'hp)) * (16 : Int)^pos := by
  unfold radix16Value
  calc
    _ = ∑ i : Fin 64, ((digits[i.val]'i.isLt) * (16 : Int)^i.val +
        if i = ⟨pos, hp⟩ then (d - (digits[pos]'hp)) * (16 : Int)^pos else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases same : i = ⟨pos, hp⟩
      · subst i
        simp only [Vector.getElem_set, ↓reduceIte]
        ring
      · have ne : pos ≠ i.val := by intro eq; apply same; exact Fin.ext eq.symm
        simp only [Vector.getElem_set, ne, ↓reduceIte, same, add_zero]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem nibbles_zero_tail (a : Scalar.Value) (count : Nat) (bound : count ≤ 32) :
    ∀ j : Fin 64, 2 * count ≤ j.val → (Scalar.Radix16.nibbles a count)[j.val] = 0 := by
  induction count with
  | zero => intro j _; exact Vector.getElem_replicate _
  | succ count ih =>
    have hc : count < 32 := by omega
    rw [Scalar.Radix16.nibbles, dite_eq_left hc]
    intro j hj
    simp only [Scalar.Radix16.nibbleStep, Vector.getElem_set,
      show 2 * count + 1 ≠ j.val by omega, show 2 * count ≠ j.val by omega, ↓reduceIte]
    exact ih (by omega) j (by omega)

private theorem nibbles_value (a : Scalar.Value) (count : Nat) (bound : count ≤ 32) :
    radix16Value (Scalar.Radix16.nibbles a count) =
      ∑ j ∈ Finset.range count, (a.bytes.toArray[j]!.toNat : Int) * (16 : Int)^(2 * j) := by
  induction count with
  | zero => simp [Scalar.Radix16.nibbles, radix16Value]
  | succ count ih =>
    have hc : count < 32 := by omega
    have h0 : 2 * count < 64 := by omega
    have h1 : 2 * count + 1 < 64 := by omega
    have lowZero := nibbles_zero_tail a count (by omega) ⟨2 * count, h0⟩ (by dsimp only; omega)
    have highZero := nibbles_zero_tail a count (by omega) ⟨2 * count + 1, h1⟩ (by dsimp only; omega)
    have byteEq : a.bytes.toArray[count]!.toNat = a.bytes[count].toNat := by
      rw [getElem!_pos a.bytes.toArray count (by simpa using hc), Vector.getElem_toArray]
    rw [Scalar.Radix16.nibbles, dite_eq_left hc, Scalar.Radix16.nibbleStep,
      value_set, value_set]
    simp only [Vector.getElem_set, show 2 * count ≠ 2 * count + 1 by omega,
      ↓reduceIte, lowZero, highZero, sub_zero, bot_half_value, top_half_value]
    rw [ih (by omega), Finset.sum_range_succ, byteEq, pow_succ]
    have byte : (a.bytes[count].toNat % 16 : Nat) +
        16 * (a.bytes[count].toNat / 16 : Nat) = (a.bytes[count].toNat : Int) := by omega
    linear_combination (16 : Int)^(2 * count) * byte

private def nibbleBounds (digits : Scalar.Radix16) : Prop :=
  ∀ j : Fin 64, 0 ≤ (digits[j.val]'j.isLt) ∧
    (digits[j.val]'j.isLt) ≤ if j.val = 63 then 7 else 15

private theorem nibbles_bounds (a : Scalar.Value) (high : (a.bytes[31]'(by decide)).toNat < 128)
    (count : Nat) : nibbleBounds (Scalar.Radix16.nibbles a count) := by
  induction count with
  | zero =>
    intro j
    simp only [Scalar.Radix16.nibbles, Vector.getElem_replicate]
    split_ifs <;> omega
  | succ count ih =>
    rw [Scalar.Radix16.nibbles]
    split
    · rename_i hc
      intro j
      simp only [Scalar.Radix16.nibbleStep, Vector.getElem_set]
      by_cases top : 2 * count + 1 = j.val
      · simp only [top, ↓reduceIte, top_half_value]
        have bound := UInt8.toNat_lt a.bytes[count]
        by_cases last : j.val = 63
        · have eq : count = 31 := by omega
          simp only [last, ↓reduceIte]
          subst count
          omega
        · simp only [last, ↓reduceIte]
          omega
      · simp only [top, ↓reduceIte]
        by_cases bot : 2 * count = j.val
        · simp only [bot, ↓reduceIte, bot_half_value,
            show j.val ≠ 63 by omega]
          omega
        · simpa only [bot, ↓reduceIte] using ih j
    · exact ih

private def recenterModel (digits : Scalar.Radix16) (i : Fin 63) : Scalar.Radix16 :=
  let current := digits[i.val]'(by omega)
  let carry := (current + 8) / 16
  (digits.set i.val (current - carry * 16) (by omega)).set (i.val + 1)
    ((digits[i.val + 1]'(by omega)) + carry) (by omega)

private theorem source_recenter_step (digits : Scalar.Radix16) (i : Fin 63)
    (current : 0 ≤ (digits[i.val]'(by omega)) ∧ (digits[i.val]'(by omega)) ≤ 16)
    (next : 0 ≤ (digits[i.val + 1]'(by omega)) ∧ (digits[i.val + 1]'(by omega)) ≤ 15) :
    Scalar.Radix16.recenterStep digits i = recenterModel digits i := by
  let d := digits[i.val]'(by omega)
  let c := (d + 8) / 16
  have hc : 0 ≤ c ∧ c ≤ 1 := by dsimp only [c, d]; omega
  have hd : -8 ≤ d - c * 16 ∧ d - c * 16 < 8 := by dsimp only [c]; omega
  dsimp only [Scalar.Radix16.recenterStep, recenterModel]
  rw [signed_byte_value ((digits[i.val]'(by omega)) + 8) (by omega) (by omega),
    Int.shiftRight_eq_div_pow, Int.shiftLeft_eq]
  simp only [show (2 : Int)^4 = 16 from rfl]
  change (digits.set i.val (Scalar.Radix16.signedByte
    (d - Scalar.Radix16.signedByte (c * 16))) _).set (i.val + 1)
      (Scalar.Radix16.signedByte
        (((digits.set i.val (Scalar.Radix16.signedByte
          (d - Scalar.Radix16.signedByte (c * 16))) _)[i.val + 1]'(by omega)) + c)) _ =
    (digits.set i.val (d - c * 16) _).set (i.val + 1)
      ((digits[i.val + 1]'(by omega)) + c) _
  rw [signed_byte_value (c * 16) (by omega) (by omega),
    signed_byte_value (d - c * 16) (by omega) (by omega)]
  simp only [Vector.getElem_set, show i.val ≠ i.val + 1 by omega, ↓reduceIte]
  rw [signed_byte_value ((digits[i.val + 1]'(by omega)) + c) (by omega) (by omega)]

private theorem recenter_model_value (digits : Scalar.Radix16) (i : Fin 63) :
    radix16Value (recenterModel digits i) = radix16Value digits := by
  rw [recenterModel, value_set, value_set]
  simp only [Vector.getElem_set, show i.val ≠ i.val + 1 by omega, ↓reduceIte, pow_succ]
  ring

private structure CarryInvariant (digits : Scalar.Radix16) (count : Nat) : Prop where
  processed : ∀ j : Fin 64, j.val < count →
    -8 ≤ (digits[j.val]'j.isLt) ∧ (digits[j.val]'j.isLt) < 8
  current : ∀ hc : count < 64,
    0 ≤ (digits[count]'hc) ∧ (digits[count]'hc) ≤ if count = 63 then 8 else 16
  tail : ∀ j : Fin 64, count < j.val →
    0 ≤ (digits[j.val]'j.isLt) ∧ (digits[j.val]'j.isLt) ≤ if j.val = 63 then 7 else 15

private theorem initial_carry_invariant (digits : Scalar.Radix16)
    (bounds : nibbleBounds digits) : CarryInvariant digits 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    omega
  · intro _
    have first := bounds ⟨0, by decide⟩
    dsimp only at first
    norm_num only [show (0 : Nat) ≠ 63 by decide, ↓reduceIte] at first ⊢
    omega
  · intro j _
    exact bounds j

private theorem recenter_model_invariant (digits : Scalar.Radix16) (i : Fin 63)
    (inv : CarryInvariant digits i.val) :
    CarryInvariant (recenterModel digits i) (i.val + 1) := by
  let d := digits[i.val]'(by omega)
  let c := (d + 8) / 16
  have current := inv.current (by omega)
  simp only [show i.val ≠ 63 by omega, ↓reduceIte] at current
  have hc : 0 ≤ c ∧ c ≤ 1 := by dsimp only [c, d]; omega
  have hd : -8 ≤ d - c * 16 ∧ d - c * 16 < 8 := by dsimp only [c]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold recenterModel
    simp only [Vector.getElem_set, show i.val + 1 ≠ j.val by omega, ↓reduceIte]
    by_cases same : i.val = j.val
    · simp only [same, ↓reduceIte]
      simpa only [d, c, same] using hd
    · simp only [same, ↓reduceIte]
      exact inv.processed j (by omega)
  · intro _
    have next := inv.tail ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
    dsimp only at next
    unfold recenterModel
    simp only [Vector.getElem_set, ↓reduceIte]
    change 0 ≤ (digits[i.val + 1]'(by omega)) + c ∧
      (digits[i.val + 1]'(by omega)) + c ≤ if i.val + 1 = 63 then 8 else 16
    split_ifs at next ⊢ <;> omega
  · intro j hj
    unfold recenterModel
    simp only [Vector.getElem_set, show i.val + 1 ≠ j.val by omega,
      show i.val ≠ j.val by omega, ↓reduceIte]
    exact inv.tail j (by omega)

private theorem recenter_correct (digits : Scalar.Radix16) (bounds : nibbleBounds digits)
    (count : Nat) (limit : count ≤ 63) :
    radix16Value (Scalar.Radix16.recenter digits count) = radix16Value digits ∧
      CarryInvariant (Scalar.Radix16.recenter digits count) count := by
  induction count with
  | zero => exact ⟨rfl, initial_carry_invariant digits bounds⟩
  | succ count ih =>
    have lt : count < 63 := by omega
    obtain ⟨value, inv⟩ := ih (by omega)
    have current := inv.current (by omega)
    simp only [show count ≠ 63 by omega, ↓reduceIte] at current
    have next := inv.tail ⟨count + 1, by omega⟩ (by dsimp only; omega)
    have next' : 0 ≤ (Scalar.Radix16.recenter digits count)[count + 1] ∧
        (Scalar.Radix16.recenter digits count)[count + 1] ≤ 15 := by
      dsimp only at next
      split_ifs at next <;> omega
    rw [Scalar.Radix16.recenter, dite_eq_left lt,
      source_recenter_step _ ⟨count, lt⟩ current next']
    exact ⟨(recenter_model_value _ _).trans value, recenter_model_invariant _ _ inv⟩

private theorem nibbles_full_value (a : Scalar.Value) :
    radix16Value (Scalar.Radix16.nibbles a 32) = (scalarBytesNat a : Int) := by
  rw [nibbles_value a 32 (by decide)]
  change _ = (bytesNat a.bytes : Int)
  rw [bytesNat_eq_sum_range]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change ((2 : Int)^4)^(2 * j) = (2 : Int)^(8 * j)
  rw [← pow_mul]
  congr 1
  omega

/-- The source high-bit precondition yields the exact documented digit ranges and value. -/
theorem scalar_radix16_tight (a : Scalar.Value) (bound : scalarBytesNat a < 2^255) :
    Radix16DigitsTight (Scalar.as_radix_16 a) ∧
      radix16Value (Scalar.as_radix_16 a) = (scalarBytesNat a : Int) := by
  have term := bytesNat_term_le a.bytes ⟨31, by decide⟩
  change 2^(8 * 31) * (a.bytes[31]'(by decide)).toNat ≤ scalarBytesNat a at term
  have high : (a.bytes[31]'(by decide)).toNat < 128 := by
    norm_num only [Nat.reduceMul, Nat.reducePow] at term bound
    omega
  obtain ⟨value, inv⟩ := recenter_correct (Scalar.Radix16.nibbles a 32)
    (nibbles_bounds a high 32) 63 (by decide)
  refine ⟨?_, value.trans (nibbles_full_value a)⟩
  refine ⟨?_, ?_⟩
  · intro i
    exact inv.processed ⟨i.val, by omega⟩ i.isLt
  · simpa only [Scalar.as_radix_16, ↓reduceIte, Nat.cast_zero] using inv.current (by decide)

/-- Each direct digit fits the source table, and their weighted sum reconstructs the bytes. -/
theorem scalar_radix16_value (a : Scalar.Value) (bound : scalarBytesNat a < 2^255) :
    Radix16Digits (Scalar.as_radix_16 a) ∧
      radix16Value (Scalar.as_radix_16 a) = (scalarBytesNat a : Int) := by
  obtain ⟨tight, value⟩ := scalar_radix16_tight a bound
  refine ⟨?_, value⟩
  intro i
  by_cases interior : i.val < 63
  · have range := tight.1 ⟨i.val, interior⟩
    dsimp only at range
    omega
  · have last : i.val = 63 := by omega
    have range := tight.2
    simp only [last]
    omega

/-- Canonical source scalars satisfy the high-bit bound needed by radix-16 recoding. -/
theorem scalar_radix16_of_wf (a : Scalar.Value) (valid : a.WF) :
    Radix16Digits (Scalar.as_radix_16 a) ∧
      radix16Value (Scalar.as_radix_16 a) = (scalarBytesNat a : Int) := by
  apply scalar_radix16_value a
  have canonical := (scalar_wf_iff_canonical a).mp valid
  exact lt_trans canonical (by decide : L < 2^255)

end Solanalib.Math.Curve25519Dalek
