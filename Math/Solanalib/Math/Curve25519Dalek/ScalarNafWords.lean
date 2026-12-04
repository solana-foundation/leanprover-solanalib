import Solanalib.Math.Curve25519Dalek.ScalarBytes
import Solanalib.Specs.Curve25519Dalek.ScalarNaf

/-!
# Direct NAF word windows

The existing width-five proof accounts for both single-word and crossing-word reads.
Here the same power-of-two arithmetic is connected directly to the byte-loading fold.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 256

attribute [local irreducible] Scalar52.load8

/-- All five source words, including the zero sentinel, are the corresponding integer slices. -/
theorem naf5_words_value (a : Scalar.Value) (j : Nat) (hj : j < 5) :
    (Scalar.Naf5.words a).toArray[j]! = bytesNat a.bytes / 2^(64 * j) % 2^64 := by
  interval_cases j
  · simpa [Scalar.Naf5.words] using
      scalar52_load8_slice a.bytes 0 (by decide)
  · simpa [Scalar.Naf5.words] using
      scalar52_load8_slice a.bytes 8 (by decide)
  · simpa [Scalar.Naf5.words] using
      scalar52_load8_slice a.bytes 16 (by decide)
  · simpa [Scalar.Naf5.words] using
      scalar52_load8_slice a.bytes 24 (by decide)
  · change 0 = bytesNat a.bytes / 2^256 % 2^64
    rw [Nat.div_eq_of_lt (bytesNat_bound a.bytes)]
    rfl

private theorem single_word_window (q r : Nat) (hr : r + 5 ≤ 64) :
    (q % 2^64 / 2^r) % 32 = q / 2^r % 32 := by
  rw [show (64 : Nat) = r + (64 - r) by omega, Nat.pow_add,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 5 ≤ 64 - r by omega))

private theorem quotient_split (q r : Nat) (hr : r ≤ 64) :
    q / 2^r = q % 2^64 / 2^r + q / 2^64 * 2^(64 - r) := by
  have power : 2^64 = 2^(64 - r) * 2^r := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  conv_lhs => rw [← Nat.mod_add_div q (2^64), power]
  rw [show q % (2^(64 - r) * 2^r) +
      2^(64 - r) * 2^r * (q / (2^(64 - r) * 2^r)) =
      q % (2^(64 - r) * 2^r) + (q / (2^(64 - r) * 2^r) * 2^(64 - r)) * 2^r by ring,
    Nat.add_mul_div_right _ _ (by positivity), ← power]

private theorem cross_word_window (q r : Nat) (hr : r < 64) :
    ((q % 2^64 / 2^r) |||
      (((q / 2^64 % 2^64) <<< (64 - r)) % 2^64)) % 32 = q / 2^r % 32 := by
  have lowBound : q % 2^64 / 2^r < 2^(64 - r) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hr)]
    exact Nat.mod_lt _ (by positivity)
  change _ % 2^5 = _ % 2^5
  rw [Nat.or_mod_two_pow, Nat.mod_mod_of_dvd _ (by decide : 2^5 ∣ 2^64),
    ← Nat.or_mod_two_pow]
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lowBound, Nat.shiftLeft_eq]
  rw [quotient_split q r (by omega)]
  rw [Nat.add_comm (q % 2^64 / 2^r)]
  exact (Nat.ModEq.mul_right (2^(64 - r))
    (Nat.mod_mod_of_dvd (q / 2^64) (by decide : 2^5 ∣ 2^64))).add_right _

/-- The actual source word-read branch exposes the next five scalar bits. -/
theorem naf5_read_window (a : Scalar.Value) (pos : Nat) (hp : pos < 256) :
    Scalar.Naf5.read (Scalar.Naf5.words a) pos % 32 =
      bytesNat a.bytes / 2^pos % 32 := by
  have indexBound : pos / 64 < 4 := by omega
  have bitBound : pos % 64 < 64 := Nat.mod_lt _ (by decide)
  have suffix : bytesNat a.bytes / 2^pos =
      (bytesNat a.bytes / 2^(64 * (pos / 64))) / 2^(pos % 64) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod]
  have next : bytesNat a.bytes / 2^(64 * (1 + pos / 64)) =
      (bytesNat a.bytes / 2^(64 * (pos / 64))) / 2^64 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2
    omega
  simp only [Scalar.Naf5.read, Nat.shiftRight_eq_div_pow]
  rw [naf5_words_value a (pos / 64) (by omega), suffix]
  split
  · exact single_word_window _ _ (by omega)
  · rw [naf5_words_value a (1 + pos / 64) (by omega), next]
    exact cross_word_window _ _ bitBound

end Solanalib.Math.Curve25519Dalek
