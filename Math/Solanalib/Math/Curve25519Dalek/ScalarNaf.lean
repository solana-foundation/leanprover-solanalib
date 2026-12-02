import Solanalib.Math.Curve25519Dalek.ScalarNafWords
import Solanalib.Math.Curve25519Dalek.ScalarReduction

/-!
# Direct width-five recoding correctness

This adapts the existing complete width-five carry invariant. Exact reconstruction requires
the source high-bit bound. The terminating source loop also establishes the odd-digit bounds
needed by the concrete lookup table, including negative digits and the final carry.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

/-- The signed-digit array represents its weighted integer sum. -/
def naf5Value (digits : Scalar.Naf5) : Int :=
  ∑ i : Fin 256, (digits[i.val]'i.isLt) * (2 : Int)^i.val

/-- Exactly the table-index property of the source width-five digits. -/
def Naf5Digits (digits : Scalar.Naf5) : Prop :=
  ∀ i : Fin 256, (digits[i.val]'i.isLt) = 0 ∨
    ((digits[i.val]'i.isLt).natAbs < 16 ∧ Odd (digits[i.val]'i.isLt))

private def digit (window : Nat) : Int :=
  if window < 16 then window else (window : Int) - 32

private def carry (window : Nat) : Nat := if window < 16 then 0 else 1

private def zeroTail (a : Scalar.Naf5) (pos : Nat) : Prop :=
  ∀ j : Fin 256, pos ≤ j.val → (a[j.val]'j.isLt) = 0

private def accumulator (n : Nat) (s : Scalar.Naf5.State) : Prop :=
  (n : Int) = naf5Value s.digits + (2 : Int)^s.pos * ((n / 2^s.pos : Nat) + s.carry)

private def stepModel (buffer : Nat) (s : Scalar.Naf5.State) (hp : s.pos < 256) :
    Scalar.Naf5.State :=
  let window := buffer % 32 + s.carry
  if window % 2 = 0 then ⟨s.digits, s.pos + 1, s.carry⟩
  else ⟨s.digits.set s.pos (digit window) hp, s.pos + 5, carry window⟩

private theorem even_step (q c : Nat) (hc : c ≤ 1) (he : (q % 32 + c) % 2 = 0) :
    q + c = 2 * (q / 2 + c) := by omega

private theorem odd_step (q c : Nat) :
    (q : Int) + c = digit (q % 32 + c) +
      32 * ((q / 32 : Nat) + carry (q % 32 + c) : Int) := by
  unfold digit carry
  split <;> omega

private theorem digit_bounds (w : Nat) (hw : w ≤ 32) (ho : w % 2 = 1) :
    (digit w).natAbs < 16 ∧ Odd (digit w) := by
  unfold digit
  split <;> constructor
  · omega
  · exact Int.odd_iff.mpr (by omega)
  · omega
  · exact Int.odd_iff.mpr (by omega)

private theorem signed_byte_value (x : Int) (lo : -128 ≤ x) (hi : x < 128) :
    Scalar.Naf5.signedByte x = x := by
  unfold Scalar.Naf5.signedByte
  omega

private theorem source_step (words : Vector Nat 5) (s : Scalar.Naf5.State)
    (hp : s.pos < 256) (hc : s.carry ≤ 1) :
    Scalar.Naf5.step words s hp = stepModel (Scalar.Naf5.read words s.pos) s hp := by
  have mask (x : Nat) : x &&& 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
  have parity (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1
  let window := Scalar.Naf5.read words s.pos % 32 + s.carry
  have hw : window ≤ 32 := by
    have := Nat.mod_lt (Scalar.Naf5.read words s.pos) (by decide : 0 < 32)
    dsimp only [window]
    omega
  have win : (s.carry + (Scalar.Naf5.read words s.pos &&& 31)) % 2^64 = window := by
    rw [mask, Nat.add_comm]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Scalar.Naf5.step, win, parity, beq_iff_eq, stepModel]
  change (if window % 2 = 0 then ⟨s.digits, s.pos + 1, s.carry⟩
    else if window < 16 then ⟨s.digits.set s.pos (Scalar.Naf5.signedByte window) hp,
      s.pos + 5, 0⟩
    else ⟨s.digits.set s.pos (Scalar.Naf5.signedByte
      (Scalar.Naf5.signedByte window - Scalar.Naf5.signedByte 32)) hp,
      s.pos + 5, 1⟩ : Scalar.Naf5.State) =
    (if window % 2 = 0 then ⟨s.digits, s.pos + 1, s.carry⟩
    else ⟨s.digits.set s.pos (digit window) hp, s.pos + 5, carry window⟩)
  split
  · rfl
  · rw [signed_byte_value (window : Int) (by omega) (by omega)]
    by_cases below : window < 16
    · simp only [below, ↓reduceIte, digit, carry]
    · simp only [below, ↓reduceIte, digit, carry]
      rw [signed_byte_value 32 (by omega) (by omega),
        signed_byte_value ((window : Int) - 32) (by omega) (by omega)]

private theorem value_set (a : Scalar.Naf5) (pos : Nat) (hp : pos < 256) (d : Int)
    (hz : (a[pos]'hp) = 0) :
    naf5Value (a.set pos d hp) = naf5Value a + d * (2 : Int)^pos := by
  unfold naf5Value
  calc
    _ = ∑ i : Fin 256, ((a[i.val]'i.isLt) * (2 : Int)^i.val +
        if i = ⟨pos, hp⟩ then d * (2 : Int)^pos else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases same : i = ⟨pos, hp⟩
      · subst i
        simp only [Vector.getElem_set, ↓reduceIte, hz, zero_mul, zero_add]
      · have ne : pos ≠ i.val := by intro eq; apply same; exact Fin.ext eq.symm
        simp only [Vector.getElem_set, ne, ↓reduceIte, same, add_zero]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem step_bounds (buffer : Nat) (s : Scalar.Naf5.State) (hp : s.pos < 256)
    (hc : s.carry ≤ 1) (hd : Naf5Digits s.digits) :
    Naf5Digits (stepModel buffer s hp).digits ∧
      s.pos < (stepModel buffer s hp).pos ∧ (stepModel buffer s hp).pos ≤ 260 ∧
      (stepModel buffer s hp).carry ≤ 1 := by
  dsimp only [stepModel]
  split
  · dsimp only
    exact ⟨hd, by omega, by omega, hc⟩
  · rename_i odd
    dsimp only
    have hw : buffer % 32 + s.carry ≤ 32 := by omega
    have ho : (buffer % 32 + s.carry) % 2 = 1 := by omega
    refine ⟨?_, by omega, by omega, ?_⟩
    · intro i
      by_cases same : s.pos = i.val
      · simp only [Vector.getElem_set, same, ↓reduceIte]
        exact Or.inr (digit_bounds _ hw ho)
      · simpa only [Vector.getElem_set, same, ↓reduceIte] using hd i
    · unfold carry
      split <;> omega

private theorem step_zero_tail (buffer : Nat) (s : Scalar.Naf5.State) (hp : s.pos < 256)
    (hz : zeroTail s.digits s.pos) :
    zeroTail (stepModel buffer s hp).digits (stepModel buffer s hp).pos := by
  dsimp only [stepModel]
  split
  · dsimp only
    intro j hj
    exact hz j (by omega)
  · dsimp only
    intro j hj
    rw [Vector.getElem_set, ite_eq_right (show s.pos ≠ j.val by omega)]
    exact hz j (by omega)

private theorem quotient_advance (n pos k : Nat) :
    n / 2^(pos + k) = (n / 2^pos) / 2^k := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem quotient_small (n pos : Nat) (hn : n < 2^255) (hp : 251 ≤ pos) :
    n / 2^pos < 16 := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  calc
    n < 2^255 := hn
    _ ≤ 2^(pos + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 16 * 2^pos := by rw [Nat.pow_add]; ring

private theorem quotient_zero (n pos : Nat) (hn : n < 2^255) (hp : 255 ≤ pos) :
    n / 2^pos = 0 :=
  Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hp))

private theorem step_accumulator (n buffer : Nat) (s : Scalar.Naf5.State)
    (hp : s.pos < 256) (hc : s.carry ≤ 1) (hz : zeroTail s.digits s.pos)
    (hv : accumulator n s) (hwindow : buffer % 32 = n / 2^s.pos % 32) :
    accumulator n (stepModel buffer s hp) := by
  dsimp only [stepModel]
  unfold accumulator at hv ⊢
  split
  · rename_i even
    have he := even_step (n / 2^s.pos) s.carry hc (by rwa [← hwindow])
    simp only at *
    rw [hv, quotient_advance, pow_one]
    have he' := congrArg (fun x : Nat => (x : Int)) he
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he'
    rw [pow_succ]
    linear_combination (2 : Int)^s.pos * he'
  · have he := odd_step (n / 2^s.pos) s.carry
    rw [← hwindow] at he
    simp only at *
    rw [hv, value_set s.digits s.pos hp _ (hz ⟨s.pos, hp⟩ (Nat.le_refl _)),
      quotient_advance, show (2 : Nat)^5 = 32 from rfl, pow_add]
    norm_num only [show (2 : Int)^5 = 32 from rfl]
    linear_combination (2 : Int)^s.pos * he

private theorem step_final_carry (n buffer : Nat) (s : Scalar.Naf5.State)
    (hp : s.pos < 256) (hn : n < 2^255) (hc : s.carry ≤ 1)
    (hwindow : buffer % 32 = n / 2^s.pos % 32)
    (hfinal : 256 ≤ (stepModel buffer s hp).pos) :
    (stepModel buffer s hp).carry = 0 := by
  dsimp only [stepModel] at hfinal ⊢
  split at hfinal
  · rename_i even
    simp only [even, ↓reduceIte]
    dsimp only at hfinal
    have hq := quotient_zero n s.pos hn (by omega)
    rw [hwindow, hq] at even
    omega
  · rename_i odd
    simp only [odd, ↓reduceIte]
    dsimp only at hfinal
    have hq := quotient_small n s.pos hn (by omega)
    have low : buffer % 32 < 16 := by rw [hwindow]; exact lt_of_le_of_lt (Nat.mod_le _ _) hq
    have hw : buffer % 32 + s.carry < 16 := by omega
    exact ite_eq_left hw

private theorem loop_digits (words : Vector Nat 5) :
    ∀ (fuel : Nat) (s : Scalar.Naf5.State), s.carry ≤ 1 → Naf5Digits s.digits →
      Naf5Digits (Scalar.Naf5.loop words fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s _ hd; exact hd
  | succ fuel ih =>
    intro s hc hd
    rw [Scalar.Naf5.loop]
    split
    · rename_i hp
      rw [source_step words s hp hc]
      have bounds := step_bounds (Scalar.Naf5.read words s.pos) s hp hc hd
      exact ih _ bounds.2.2.2 bounds.1
    · exact hd

/-- Table indices are safe for every stored byte array, independently of canonicality. -/
theorem scalar_naf5_digits (a : Scalar.Value) : Naf5Digits (Scalar.non_adjacent_form5 a) := by
  apply loop_digits (Scalar.Naf5.words a) 256
    ⟨Vector.replicate 256 0, 0, 0⟩ (by decide)
  intro i
  exact Or.inl (Vector.getElem_replicate _)

private theorem loop_correct (n : Nat) (words : Vector Nat 5)
    (hn : n < 2^255)
    (hread : ∀ pos, pos < 256 → Scalar.Naf5.read words pos % 32 = n / 2^pos % 32) :
    ∀ (fuel : Nat) (s : Scalar.Naf5.State), 256 ≤ fuel + s.pos →
      s.carry ≤ 1 → Naf5Digits s.digits → zeroTail s.digits s.pos →
      accumulator n s → (256 ≤ s.pos → s.carry = 0) →
      Naf5Digits (Scalar.Naf5.loop words fuel s) ∧
        naf5Value (Scalar.Naf5.loop words fuel s) = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro s enough hc hd hz hv hf
    have pos : 256 ≤ s.pos := by omega
    have zero := quotient_zero n s.pos hn (by omega)
    unfold accumulator at hv
    rw [zero, hf pos] at hv
    simp only [Nat.cast_zero, add_zero, mul_zero] at hv
    exact ⟨hd, hv.symm⟩
  | succ fuel ih =>
    intro s enough hc hd hz hv hf
    rw [Scalar.Naf5.loop]
    split
    · rename_i hp
      rw [source_step words s hp hc]
      let buffer := Scalar.Naf5.read words s.pos
      have window := hread s.pos hp
      have bounds := step_bounds buffer s hp hc hd
      exact ih (stepModel buffer s hp) (by omega) bounds.2.2.2 bounds.1
        (step_zero_tail buffer s hp hz)
        (step_accumulator n buffer s hp hc hz hv window)
        (step_final_carry n buffer s hp hn hc window)
    · rename_i hp
      have pos : 256 ≤ s.pos := by omega
      have zero := quotient_zero n s.pos hn (by omega)
      unfold accumulator at hv
      rw [zero, hf pos] at hv
      simp only [Nat.cast_zero, add_zero, mul_zero] at hv
      exact ⟨hd, hv.symm⟩

/-- The complete direct source recoding has safe digits and reconstructs the input integer. -/
theorem scalar_naf5_value (a : Scalar.Value) (bound : scalarBytesNat a < 2^255) :
    Naf5Digits (Scalar.non_adjacent_form5 a) ∧
      naf5Value (Scalar.non_adjacent_form5 a) = (scalarBytesNat a : Int) := by
  apply loop_correct (scalarBytesNat a) (Scalar.Naf5.words a) bound
    (naf5_read_window a) 256 ⟨Vector.replicate 256 0, 0, 0⟩ (by decide) (by decide)
  · intro i
    exact Or.inl (Vector.getElem_replicate _)
  · intro j _
    exact Vector.getElem_replicate _
  · simp only [accumulator, naf5Value, Vector.getElem_replicate, zero_mul,
      Finset.sum_const_zero, pow_zero, Nat.div_one, Nat.cast_zero, add_zero, zero_add, one_mul]
  · dsimp only
    omega

/-- Canonical source scalars meet the recoding bound required by serial Straus. -/
theorem scalar_naf5_of_wf (a : Scalar.Value) (valid : a.WF) :
    Naf5Digits (Scalar.non_adjacent_form5 a) ∧
      naf5Value (Scalar.non_adjacent_form5 a) = (scalarBytesNat a : Int) := by
  apply scalar_naf5_value a
  have canonical := (scalar_wf_iff_canonical a).mp valid
  exact lt_trans canonical (by decide : L < 2^255)

end Solanalib.Math.Curve25519Dalek
