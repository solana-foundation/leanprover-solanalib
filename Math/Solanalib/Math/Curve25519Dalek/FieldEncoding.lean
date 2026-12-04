import Solanalib.Math.Curve25519Dalek.FieldSquaring
import Solanalib.Math.Curve25519Dalek.ScalarBytes

/-!
# Canonical field serialization

The limb recomposition and canonical carry reduction proofs adapt the existing
`FieldElement51::as_bytes` development to the direct byte and limb representations.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

private theorem carry_quotient (f0 f1 f2 f3 f4 : Nat) :
    (((((f0 + 19) / 2^51 + f1) / 2^51 + f2) / 2^51 + f3) / 2^51 + f4) / 2^51 =
      (f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 + 2^204 * f4 + 19) / 2^255 := by
  omega
private theorem carry_remainder (f0 f1 f2 f3 f4 : Nat) :
    f0 % 2^51 + 2^51 * ((f1 + f0 / 2^51) % 2^51) +
      2^102 * ((f2 + (f1 + f0 / 2^51) / 2^51) % 2^51) +
      2^153 * ((f3 + (f2 + (f1 + f0 / 2^51) / 2^51) / 2^51) % 2^51) +
      2^204 * ((f4 + (f3 + (f2 + (f1 + f0 / 2^51) / 2^51) / 2^51) / 2^51) % 2^51) =
        (f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 + 2^204 * f4) % 2^255 := by
  omega
private theorem conditional_reduce (f : Nat) (hf : f < 2 * (2^255 - 19)) :
    (f + 19 * ((f + 19) / 2^255)) % 2^255 = f % (2^255 - 19) := by
  by_cases belowPrime : f < 2^255 - 19
  · have q0 : (f + 19) / 2^255 = 0 := by omega
    rw [q0]
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [Nat.mod_eq_of_lt belowPrime, Nat.mod_eq_of_lt (by omega : f < 2^255)]
  · have q1 : (f + 19) / 2^255 = 1 := by omega
    rw [q1]
    simp only [Nat.mul_one]
    omega

private lemma canonical_reduction_mod_p
    (f0 f1 f2 f3 f4 : ℕ)
    (hF : f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 + 2^204 * f4 < 2 * (2^255 - 19))
    (q : ℕ)
    (hq : q = (((((f0 + 19) / 2^51 + f1) / 2^51 + f2) / 2^51 + f3) / 2^51 + f4) / 2^51)
    (l0 l1 l2 l3 l4 : ℕ)
    (hl0 : l0 = (f0 + 19 * q) % 2^51)
    (hl1 : l1 = (f1 + (f0 + 19 * q) / 2^51) % 2^51)
    (hl2 : l2 = (f2 + (f1 + (f0 + 19 * q) / 2^51) / 2^51) % 2^51)
    (hl3 : l3 = (f3 + (f2 + (f1 + (f0 + 19 * q) / 2^51) / 2^51) / 2^51) % 2^51)
    (hl4 : l4 =
      (f4 + (f3 + (f2 + (f1 + (f0 + 19 * q) / 2^51) / 2^51) / 2^51) / 2^51) % 2^51) :
    (l0 + 2^51 * l1 + 2^102 * l2 + 2^153 * l3 + 2^204 * l4) % (2^255 - 19) =
      (f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 + 2^204 * f4) % (2^255 - 19) ∧
    l0 + 2^51 * l1 + 2^102 * l2 + 2^153 * l3 + 2^204 * l4 < 2^255 - 19 := by
  have value : l0 + 2^51 * l1 + 2^102 * l2 + 2^153 * l3 + 2^204 * l4 =
      (f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 + 2^204 * f4) % (2^255 - 19) := by
    rw [hl0, hl1, hl2, hl3, hl4, carry_remainder, hq, carry_quotient]
    convert conditional_reduce (f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 +
      2^204 * f4) hF using 1
    congr 1
    ring
  constructor
  · rw [value, Nat.mod_mod]
  · rw [value]
    exact Nat.mod_lt _ (by decide)

private def pack51 (a : FieldElement51) : Vector UInt8 32 :=
  let s := a.limbs
  let byte := UInt8.ofNat
  #v[byte s[0], byte (s[0] >>> 8), byte (s[0] >>> 16), byte (s[0] >>> 24),
    byte (s[0] >>> 32), byte (s[0] >>> 40),
    byte ((s[0] >>> 48) ||| (FieldElement51.word (s[1] <<< 3))),
    byte (s[1] >>> 5), byte (s[1] >>> 13), byte (s[1] >>> 21), byte (s[1] >>> 29),
    byte (s[1] >>> 37), byte ((s[1] >>> 45) ||| (FieldElement51.word (s[2] <<< 6))),
    byte (s[2] >>> 2), byte (s[2] >>> 10), byte (s[2] >>> 18), byte (s[2] >>> 26),
    byte (s[2] >>> 34), byte (s[2] >>> 42),
    byte ((s[2] >>> 50) ||| (FieldElement51.word (s[3] <<< 1))),
    byte (s[3] >>> 7), byte (s[3] >>> 15), byte (s[3] >>> 23), byte (s[3] >>> 31),
    byte (s[3] >>> 39), byte ((s[3] >>> 47) ||| (FieldElement51.word (s[4] <<< 4))),
    byte (s[4] >>> 4), byte (s[4] >>> 12), byte (s[4] >>> 20), byte (s[4] >>> 28),
    byte (s[4] >>> 36), byte (s[4] >>> 44)]

private theorem recompose_shift0 (x : Nat) (bounded : x < 2^51) :
    x % 2^8 + 2^8 * (x >>> 8 % 2^8) +
      2^16 * (x >>> 16 % 2^8) + 2^24 * (x >>> 24 % 2^8) +
      2^32 * (x >>> 32 % 2^8) + 2^40 * (x >>> 40 % 2^8) +
      2^48 * (x >>> 48 % 2^8) = x := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem recompose_shift3 (x : Nat) (bounded : x < 2^51) :
    x <<< 3 % 2^8 + 2^8 * (x >>> 5 % 2^8) +
      2^16 * (x >>> 13 % 2^8) + 2^24 * (x >>> 21 % 2^8) +
      2^32 * (x >>> 29 % 2^8) + 2^40 * (x >>> 37 % 2^8) +
      2^48 * (x >>> 45 % 2^8) = 2^3 * x := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem recompose_shift6 (x : Nat) (bounded : x < 2^51) :
    x <<< 6 % 2^8 + 2^8 * (x >>> 2 % 2^8) +
      2^16 * (x >>> 10 % 2^8) + 2^24 * (x >>> 18 % 2^8) +
      2^32 * (x >>> 26 % 2^8) + 2^40 * (x >>> 34 % 2^8) +
      2^48 * (x >>> 42 % 2^8) + 2^56 * (x >>> 50 % 2^8) = 2^6 * x := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem recompose_shift1 (x : Nat) (bounded : x < 2^51) :
    x <<< 1 % 2^8 + 2^8 * (x >>> 7 % 2^8) +
      2^16 * (x >>> 15 % 2^8) + 2^24 * (x >>> 23 % 2^8) +
      2^32 * (x >>> 31 % 2^8) + 2^40 * (x >>> 39 % 2^8) +
      2^48 * (x >>> 47 % 2^8) = 2^1 * x := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem recompose_shift4 (x : Nat) (bounded : x < 2^51) :
    x <<< 4 % 2^8 + 2^8 * (x >>> 4 % 2^8) +
      2^16 * (x >>> 12 % 2^8) + 2^24 * (x >>> 20 % 2^8) +
      2^32 * (x >>> 28 % 2^8) + 2^40 * (x >>> 36 % 2^8) +
      2^48 * (x >>> 44 % 2^8) = 2^4 * x := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem shared_shift3 (x y : Nat) (hx : x < 2^51) (hy : y < 2^51) :
    ((x >>> 48 ||| FieldElement51.word (y <<< 3)) % 2^8) =
      (x >>> 48 % 2^8) + (y <<< 3 % 2^8) := by
  have lowBound : x >>> 48 < 2^3 := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  have wordBound : y <<< 3 < 2^64 := by
    simp only [Nat.shiftLeft_eq]
    omega
  rw [field51_word_eq (y <<< 3) wordBound, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lowBound]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem shared_shift6 (x y : Nat) (hx : x < 2^51) (hy : y < 2^51) :
    ((x >>> 45 ||| FieldElement51.word (y <<< 6)) % 2^8) =
      (x >>> 45 % 2^8) + (y <<< 6 % 2^8) := by
  have lowBound : x >>> 45 < 2^6 := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  have wordBound : y <<< 6 < 2^64 := by
    simp only [Nat.shiftLeft_eq]
    omega
  rw [field51_word_eq (y <<< 6) wordBound, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lowBound]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem shared_shift1 (x y : Nat) (hx : x < 2^51) (hy : y < 2^51) :
    ((x >>> 50 ||| FieldElement51.word (y <<< 1)) % 2^8) =
      (x >>> 50 % 2^8) + (y <<< 1 % 2^8) := by
  have lowBound : x >>> 50 < 2^1 := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  have wordBound : y <<< 1 < 2^64 := by
    simp only [Nat.shiftLeft_eq]
    omega
  rw [field51_word_eq (y <<< 1) wordBound, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lowBound]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem shared_shift4 (x y : Nat) (hx : x < 2^51) (hy : y < 2^51) :
    ((x >>> 47 ||| FieldElement51.word (y <<< 4)) % 2^8) =
      (x >>> 47 % 2^8) + (y <<< 4 % 2^8) := by
  have lowBound : x >>> 47 < 2^4 := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  have wordBound : y <<< 4 < 2^64 := by
    simp only [Nat.shiftLeft_eq]
    omega
  rw [field51_word_eq (y <<< 4) wordBound, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lowBound]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem pack51_value (a : FieldElement51) (bounded : a.Bounded 51) :
    bytesNat (pack51 a) = Field51_as_Nat a := by
  have d0 := recompose_shift0 (a.limbs[0]'(by decide)) (bounded 0)
  have d1 := recompose_shift3 (a.limbs[1]'(by decide)) (bounded 1)
  have d2 := recompose_shift6 (a.limbs[2]'(by decide)) (bounded 2)
  have d3 := recompose_shift1 (a.limbs[3]'(by decide)) (bounded 3)
  have d4 := recompose_shift4 (a.limbs[4]'(by decide)) (bounded 4)
  have shared6 := shared_shift3 (a.limbs[0]'(by decide))
    (a.limbs[1]'(by decide)) (bounded 0) (bounded 1)
  have shared12 := shared_shift6 (a.limbs[1]'(by decide))
    (a.limbs[2]'(by decide)) (bounded 1) (bounded 2)
  have shared19 := shared_shift1 (a.limbs[2]'(by decide))
    (a.limbs[3]'(by decide)) (bounded 2) (bounded 3)
  have shared25 := shared_shift4 (a.limbs[3]'(by decide))
    (a.limbs[4]'(by decide)) (bounded 3) (bounded 4)
  rw [field51_value_eq, bytesNat_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num only [pack51, List.getElem!_toArray, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Nat.reduceMul, UInt8.toNat_ofNat']
  norm_num only [Nat.reducePow] at shared6 shared12 shared19 shared25
  rw [shared6, shared12, shared19, shared25]
  omega

private def encodeReduced (value : FieldElement51) : Vector UInt8 32 :=
  let h := value.limbs
  let q0 := FieldElement51.word (h[0] + 19) >>> 51
  let q1 := FieldElement51.word (h[1] + q0) >>> 51
  let q2 := FieldElement51.word (h[2] + q1) >>> 51
  let q3 := FieldElement51.word (h[3] + q2) >>> 51
  let q4 := FieldElement51.word (h[4] + q3) >>> 51
  let t0 := FieldElement51.word (h[0] + 19 * q4)
  let t1 := FieldElement51.word (h[1] + (t0 >>> 51))
  let t2 := FieldElement51.word (h[2] + (t1 >>> 51))
  let t3 := FieldElement51.word (h[3] + (t2 >>> 51))
  let t4 := FieldElement51.word (h[4] + (t3 >>> 51))
  pack51 (FieldElement51.ofLimbs (FieldElement51.low t0) (FieldElement51.low t1)
    (FieldElement51.low t2) (FieldElement51.low t3) (FieldElement51.low t4))

private theorem encoding_carry_bound (limb carry : Nat) (hl : limb < 2^52)
    (hc : carry < 20) : (limb + carry) >>> 51 < 3 ∧ limb + carry < 2^64 := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem encoding_sum_bound (limb carry : Nat) (hl : limb < 2^52)
    (hc : carry < 57) : limb + carry < 2^53 := by omega

private theorem encodeReduced_value (h : FieldElement51) (bounded : h.Bounded 52)
    (rangeBound : Field51_as_Nat h < 2 * p) :
    bytesNat (encodeReduced h) = Field51_as_Nat h % p := by
  let f0 := h.limbs[0]'(by decide)
  have hf0 : f0 < 2^52 := bounded 0
  let f1 := h.limbs[1]'(by decide)
  have hf1 : f1 < 2^52 := bounded 1
  let f2 := h.limbs[2]'(by decide)
  have hf2 : f2 < 2^52 := bounded 2
  let f3 := h.limbs[3]'(by decide)
  have hf3 : f3 < 2^52 := bounded 3
  let f4 := h.limbs[4]'(by decide)
  have hf4 : f4 < 2^52 := bounded 4
  let q0 := (f0 + 19) >>> 51
  let q1 := (f1 + q0) >>> 51
  let q2 := (f2 + q1) >>> 51
  let q3 := (f3 + q2) >>> 51
  let q4 := (f4 + q3) >>> 51
  have q0Law := encoding_carry_bound f0 19 hf0 (by decide)
  have q1Law := encoding_carry_bound f1 q0 hf1 (by
    have bound : q0 < 3 := q0Law.1
    omega)
  have q2Law := encoding_carry_bound f2 q1 hf2 (by
    have bound : q1 < 3 := q1Law.1
    omega)
  have q3Law := encoding_carry_bound f3 q2 hf3 (by
    have bound : q2 < 3 := q2Law.1
    omega)
  have q4Law := encoding_carry_bound f4 q3 hf4 (by
    have bound : q3 < 3 := q3Law.1
    omega)
  let t0 := f0 + 19 * q4
  let t1 := f1 + (t0 >>> 51)
  let t2 := f2 + (t1 >>> 51)
  let t3 := f3 + (t2 >>> 51)
  let t4 := f4 + (t3 >>> 51)
  have ht0 : t0 < 2^53 := encoding_sum_bound f0 (19 * q4) hf0 (by
    have bound : q4 < 3 := q4Law.1
    omega)
  have ht1 : t1 < 2^53 := encoding_sum_bound f1 (t0 >>> 51) hf1 (by
    simp only [Nat.shiftRight_eq_div_pow]
    omega)
  have ht2 : t2 < 2^53 := encoding_sum_bound f2 (t1 >>> 51) hf2 (by
    simp only [Nat.shiftRight_eq_div_pow]
    omega)
  have ht3 : t3 < 2^53 := encoding_sum_bound f3 (t2 >>> 51) hf3 (by
    simp only [Nat.shiftRight_eq_div_pow]
    omega)
  have ht4 : t4 < 2^53 := encoding_sum_bound f4 (t3 >>> 51) hf4 (by
    simp only [Nat.shiftRight_eq_div_pow]
    omega)
  let output := FieldElement51.ofLimbs (FieldElement51.low t0) (FieldElement51.low t1)
    (FieldElement51.low t2) (FieldElement51.low t3) (FieldElement51.low t4)
  have outputBound : output.Bounded 51 := by
    apply field51_ofLimbs_bounded 51 <;> exact Nat.mod_lt _ (by decide)
  have sourceEq : encodeReduced h = pack51 output := by
    unfold encodeReduced
    dsimp only
    rw [field51_word_eq (f0 + 19) q0Law.2,
      field51_word_eq (f1 + q0) q1Law.2,
      field51_word_eq (f2 + q1) q2Law.2,
      field51_word_eq (f3 + q2) q3Law.2,
      field51_word_eq (f4 + q3) q4Law.2,
      field51_word_eq t0 (by omega),
      field51_word_eq t1 (by omega),
      field51_word_eq t2 (by omega),
      field51_word_eq t3 (by omega),
      field51_word_eq t4 (by omega)]
  have integerBound : f0 + 2^51 * f1 + 2^102 * f2 + 2^153 * f3 + 2^204 * f4 <
      2 * (2^255 - 19) := by
    simpa only [field51_value_eq, p] using rangeBound
  have canonical := canonical_reduction_mod_p f0 f1 f2 f3 f4 integerBound q4
    (by dsimp only [q4, q3, q2, q1, q0]; simp only [Nat.shiftRight_eq_div_pow]; omega)
    (FieldElement51.low t0) (FieldElement51.low t1) (FieldElement51.low t2)
    (FieldElement51.low t3) (FieldElement51.low t4)
    (by rfl)
    (by simp only [t1, t0, FieldElement51.low, Nat.shiftRight_eq_div_pow])
    (by simp only [t2, t1, t0, FieldElement51.low, Nat.shiftRight_eq_div_pow])
    (by simp only [t3, t2, t1, t0, FieldElement51.low, Nat.shiftRight_eq_div_pow])
    (by simp only [t4, t3, t2, t1, t0, FieldElement51.low, Nat.shiftRight_eq_div_pow])
  rw [Nat.mod_eq_of_lt canonical.2] at canonical
  rw [sourceEq, pack51_value output outputBound, field51_ofLimbs_value, field51_value_eq]
  exact canonical.1

/-- Canonical source serialization represents exactly the field residue, including the
initial weak reduction, conditional subtraction, carry propagation and shared byte boundaries. -/
theorem field51_as_bytes_value (a : FieldElement51) (bounded : a.Bounded 64) :
    bytesNat (FieldElement51.as_bytes a) = Field51_as_Nat a % p := by
  change bytesNat (encodeReduced (FieldElement51.reduce a.limbs)) = _
  rw [encodeReduced_value _ (field51_reduce_bounded a bounded)
    (field51_reduce_lt_twice_prime a bounded)]
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (field51_reduce_value a bounded)

/-- The direct canonical encoding is below the field prime. -/
theorem field51_as_bytes_canonical (a : FieldElement51) (bounded : a.Bounded 64) :
    bytesNat (FieldElement51.as_bytes a) < p := by
  rw [field51_as_bytes_value a bounded]
  exact Nat.mod_lt _ (by decide)

/-- Comparing source field encodings decides precisely equality in the coordinate field. -/
theorem field51_as_bytes_eq_iff (a b : FieldElement51)
    (ha : a.Bounded 64) (hb : b.Bounded 64) :
    FieldElement51.as_bytes a = FieldElement51.as_bytes b ↔ fieldToField a = fieldToField b := by
  rw [← bytesNat_injective.eq_iff, field51_as_bytes_value a ha, field51_as_bytes_value b hb]
  exact (ZMod.natCast_eq_natCast_iff _ _ p).symm

end Solanalib.Math.Curve25519Dalek
