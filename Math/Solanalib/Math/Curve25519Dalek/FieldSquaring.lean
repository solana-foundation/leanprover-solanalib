import Solanalib.Math.Curve25519Dalek.FieldMultiplication

/-!
# Specialized squaring and repeated squaring

The pure implementation retains the source squaring formulas. Their equality to the
multiplication polynomial is a proved identity, used with the existing carry argument.
The source do-while behavior, including a zero release-profile iteration count, is retained.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

/-- Under the source limb bound, its specialized squaring coefficients produce precisely
its multiplication result. This theorem does not change the executable squaring algorithm. -/
theorem field51_squareRound_eq_mul (a : FieldElement51) (ha : a.Bounded 54) :
    FieldElement51.squareRound a = FieldElement51.mul a a := by
  have h0 : (a.limbs[0]'(by decide)) < 2^54 := ha 0
  have h1 : (a.limbs[1]'(by decide)) < 2^54 := ha 1
  have h2 : (a.limbs[2]'(by decide)) < 2^54 := ha 2
  have h3 : (a.limbs[3]'(by decide)) < 2^54 := ha 3
  have h4 : (a.limbs[4]'(by decide)) < 2^54 := ha 4
  unfold FieldElement51.squareRound FieldElement51.mul
  simp only [FieldElement51.product]
  simp only [field51_word_eq (a.limbs[0]'(by decide)) (by omega),
    field51_word_eq (a.limbs[1]'(by decide)) (by omega),
    field51_word_eq (a.limbs[2]'(by decide)) (by omega),
    field51_word_eq (a.limbs[3]'(by decide)) (by omega),
    field51_word_eq (a.limbs[4]'(by decide)) (by omega),
    field51_word_eq ((a.limbs[1]'(by decide)) * 19) (by omega),
    field51_word_eq ((a.limbs[2]'(by decide)) * 19) (by omega),
    field51_word_eq ((a.limbs[3]'(by decide)) * 19) (by omega),
    field51_word_eq ((a.limbs[4]'(by decide)) * 19) (by omega),
    field51_word_eq (19 * (a.limbs[3]'(by decide))) (by omega),
    field51_word_eq (19 * (a.limbs[4]'(by decide))) (by omega)]
  congr 1 <;> congr 1 <;> ring

/-- Each actual specialized squaring round represents squaring and returns 52-bit limbs. -/
theorem field51_squareRound_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.squareRound a).Bounded 52 ∧
      fieldToField (FieldElement51.squareRound a) = (fieldToField a)^2 := by
  rw [field51_squareRound_eq_mul a ha, pow_two]
  exact field51_mul_value a a ha ha

/-- The repeated-squaring loop preserves a 52-bit limb bound. -/
theorem field51_pow2kLoop_bounded (count : Nat) (a : FieldElement51) (ha : a.Bounded 52) :
    (FieldElement51.pow2kLoop a count).Bounded 52 := by
  induction count generalizing a with
  | zero => exact ha
  | succ count ih =>
    exact ih _ (field51_squareRound_value a (field51_bounded_mono ha (by decide))).1

/-- The pure loop computes exactly the source number of squarings. -/
theorem field51_pow2kLoop_value (count : Nat) (a : FieldElement51) (ha : a.Bounded 54) :
    fieldToField (FieldElement51.pow2kLoop a count) = (fieldToField a)^(2^count) := by
  induction count generalizing a with
  | zero => simp only [FieldElement51.pow2kLoop, pow_zero, pow_one]
  | succ count ih =>
    have squareLaw := field51_squareRound_value a ha
    rw [FieldElement51.pow2kLoop,
      ih _ (field51_bounded_mono squareLaw.1 (by decide)), squareLaw.2,
      ← pow_mul, Nat.pow_succ, Nat.mul_comm 2]

/-- The source public repeated squaring returns bounded limbs for every `u32` count.
In the selected release profile, zero wraps the do-while counter and performs `2^32` rounds. -/
theorem field51_pow2k_value (a : FieldElement51) (ha : a.Bounded 54) (count : UInt32) :
    (FieldElement51.pow2k a count).Bounded 52 ∧
      fieldToField (FieldElement51.pow2k a count) =
        (fieldToField a)^(2^(if count.toNat = 0 then 2^32 else count.toNat)) := by
  let rounds := if count.toNat = 0 then 2^32 else count.toNat
  have positive : 0 < rounds := by
    dsimp only [rounds]
    split_ifs with h
    · decide
    · omega
  constructor
  · change (FieldElement51.pow2kLoop a rounds).Bounded 52
    obtain ⟨remaining, countEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    rw [countEq, FieldElement51.pow2kLoop]
    exact field51_pow2kLoop_bounded remaining _ (field51_squareRound_value a ha).1
  · exact field51_pow2kLoop_value rounds a ha

/-- Source single squaring calls exactly one specialized round. -/
theorem field51_square_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.square a).Bounded 52 ∧
      fieldToField (FieldElement51.square a) = (fieldToField a)^2 :=
  field51_squareRound_value a ha

private theorem square2_eq_add (a : FieldElement51) :
    FieldElement51.square2 a = FieldElement51.add (FieldElement51.square a)
      (FieldElement51.square a) := by
  unfold FieldElement51.square2 FieldElement51.add FieldElement51.square
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map, Vector.getElem_zipWith]
  rw [Nat.mul_two]

/-- The source doubled square returns 53-bit limbs and twice the field square. -/
theorem field51_square2_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.square2 a).Bounded 53 ∧
      fieldToField (FieldElement51.square2 a) = 2 * (fieldToField a)^2 := by
  have squareLaw := field51_square_value a ha
  rw [square2_eq_add]
  refine ⟨field51_add_bounded _ _ squareLaw.1 squareLaw.1 (by decide), ?_⟩
  rw [field51_add_value _ _ (field51_bounded_mono squareLaw.1 (by decide))
    (field51_bounded_mono squareLaw.1 (by decide)), squareLaw.2, two_mul]

end Solanalib.Math.Curve25519Dalek
