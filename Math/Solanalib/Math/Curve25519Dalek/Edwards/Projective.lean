import Solanalib.Math.Curve25519Dalek.Edwards.Curve

/-!
# Scalar multiplication in projective coordinates

The affine Edwards addition law divides. In projective coordinates it is a polynomial map, so a
scalar multiple can be computed outright and its affine coordinates read off at the end.

## The pieces

* `Proj` — a triple `(X, Y, Z)` standing for the affine point `(X/Z, Y/Z)`.
* `projAdd` — the standard projective twisted-Edwards addition.
* `Rep t P` — `t` is a projective representative of the affine point `P`.
* `projAdd_rep` — the one substantive lemma: `projAdd` implements `+`. Completeness
  (`Ed25519.denomsNeZero`) is what makes the output `Z` non-zero, so no case analysis is needed.
* `ladder`, `smulProj` — double-and-add, structurally recursive on a fuel argument. `Nat.div` and
  `Nat.mod` on literals reduce, so no bit list has to be generated.
* `eq_of_smulProj`, `ne_zero_of_smulProj`, `ne_zero_of_smulProj_y` — read `n • P` off the ladder.
-/

namespace Solanalib.Math.Curve25519Dalek

namespace Edwards

/-- A projective point `(X, Y, Z)`, standing for the affine point `(X/Z, Y/Z)`. -/
abbrev Proj := CurveField × CurveField × CurveField

/-- The projective identity `(0 : 1 : 1)`. -/
def projZero : Proj := (0, 1, 1)

/-- Standard projective addition on a twisted Edwards curve: a polynomial map, no division. -/
def projAdd (t₁ t₂ : Proj) : Proj :=
  let X₁ := t₁.1; let Y₁ := t₁.2.1; let Z₁ := t₁.2.2
  let X₂ := t₂.1; let Y₂ := t₂.2.1; let Z₂ := t₂.2.2
  let A := Z₁ * Z₂
  let B := A * A
  let C := X₁ * X₂
  let D := Y₁ * Y₂
  let E := Ed25519.d * C * D
  let F := B - E
  let G := B + E
  (A * F * ((X₁ + Y₁) * (X₂ + Y₂) - C - D), A * G * (D - Ed25519.a * C), F * G)

/-- `t` is a projective representative of the affine point `P`. -/
def Rep (t : Proj) (P : Point Ed25519) : Prop :=
  t.2.2 ≠ 0 ∧ t.1 = P.x * t.2.2 ∧ t.2.1 = P.y * t.2.2

theorem rep_projZero : Rep projZero 0 := by
  refine ⟨one_ne_zero, ?_, ?_⟩ <;> simp [projZero]

/-- **`projAdd` implements the group operation.** The output `Z` is `B² (1 - λ)(1 + λ)`, non-zero
because `Ed25519.denomsNeZero` rules out `λ = ±1` — completeness is exactly what makes the
projective law total here, so there is no case analysis. -/
theorem projAdd_rep {t₁ t₂ : Proj} {P Q : Point Ed25519} (h₁ : Rep t₁ P) (h₂ : Rep t₂ Q) :
    Rep (projAdd t₁ t₂) (P + Q) := by
  obtain ⟨X₁, Y₁, Z₁⟩ := t₁
  obtain ⟨X₂, Y₂, Z₂⟩ := t₂
  obtain ⟨hZ₁, hX₁, hY₁⟩ := h₁
  obtain ⟨hZ₂, hX₂, hY₂⟩ := h₂
  simp only at hZ₁ hX₁ hY₁ hZ₂ hX₂ hY₂
  subst hX₁; subst hY₁; subst hX₂; subst hY₂
  obtain ⟨hden₁, hden₂⟩ := Ed25519.denomsNeZero P Q
  -- The three components, with the common factor `(Z₁ Z₂)⁴` pulled out. `E = λ · B`, so
  -- `F = B (1 - λ)` and `G = B (1 + λ)`.
  have hX3 : (projAdd (P.x * Z₁, P.y * Z₁, Z₁) (Q.x * Z₂, Q.y * Z₂, Z₂)).1
      = (Z₁ * Z₂)^4 * (1 - Ed25519.d * P.x * Q.x * P.y * Q.y) * (P.x * Q.y + P.y * Q.x) := by
    simp only [projAdd]; ring
  have hY3 : (projAdd (P.x * Z₁, P.y * Z₁, Z₁) (Q.x * Z₂, Q.y * Z₂, Z₂)).2.1
      = (Z₁ * Z₂)^4 * (1 + Ed25519.d * P.x * Q.x * P.y * Q.y)
          * (P.y * Q.y - Ed25519.a * P.x * Q.x) := by
    simp only [projAdd]; ring
  have hZ3 : (projAdd (P.x * Z₁, P.y * Z₁, Z₁) (Q.x * Z₂, Q.y * Z₂, Z₂)).2.2
      = (Z₁ * Z₂)^4 * ((1 - Ed25519.d * P.x * Q.x * P.y * Q.y)
          * (1 + Ed25519.d * P.x * Q.x * P.y * Q.y)) := by
    simp only [projAdd]; ring
  have hZ4 : ((Z₁ * Z₂)^4 : CurveField) ≠ 0 := pow_ne_zero _ (mul_ne_zero hZ₁ hZ₂)
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ3]
    exact mul_ne_zero hZ4 (mul_ne_zero hden₂ hden₁)
  · rw [hX3, hZ3, add_x]
    field_simp
  · rw [hY3, hZ3, add_y]
    field_simp

/-- Double-and-add, low bit first, structurally recursive on `fuel`. Working with `n / 2` and
`n % 2` avoids having to generate a bit list.

Info: tail-recursive on purpose. The textbook shape `let h := ladder f (n/2) t; projAdd h h` names
the recursive call twice in the body, and reduction substitutes rather than sharing, so it risks
`2^fuel` work. Here `cur` (the running `2^i • P`) and `acc` each occur once per step, so the cost is
linear in the fuel: about `f` doublings and one addition per set bit. -/
def ladder : Nat → Nat → Proj → Proj → Proj
  | 0, _, _, acc => acc
  | _ + 1, 0, _, acc => acc
  | f + 1, n, cur, acc =>
    ladder f (n / 2) (projAdd cur cur) (if n % 2 = 1 then projAdd acc cur else acc)

/-- **The ladder computes `n • C + A`**, given enough fuel. -/
theorem ladder_rep : ∀ (f n : Nat) (cur acc : Proj) (C A : Point Ed25519),
    n < 2^f → Rep cur C → Rep acc A → Rep (ladder f n cur acc) (n • C + A)
  | 0, n, cur, acc, C, A, hn, _, ha => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simpa [ladder] using ha
  | f + 1, 0, cur, acc, C, A, _, _, ha => by simpa [ladder] using ha
  | f + 1, n + 1, cur, acc, C, A, hn, hc, ha => by
    have hhalf : (n + 1) / 2 < 2^f := by
      have h2 : (n + 1) / 2 < 2^(f + 1) / 2 :=
        Nat.div_lt_div_of_lt_of_dvd ⟨2^f, by ring⟩ hn
      simpa [pow_succ, Nat.mul_div_cancel] using h2
    have hcur : Rep (projAdd cur cur) (C + C) := projAdd_rep hc hc
    by_cases hpar : (n + 1) % 2 = 1
    · have hacc : Rep (projAdd acc cur) (A + C) := projAdd_rep ha hc
      have hrec := ladder_rep f ((n + 1) / 2) (projAdd cur cur) (projAdd acc cur) (C + C) (A + C)
        hhalf hcur hacc
      have harith : ((n + 1) / 2) • (C + C) + (A + C) = (n + 1) • C + A := by
        obtain ⟨m, hm⟩ : ∃ m, (n + 1) / 2 = m := ⟨_, rfl⟩
        have hmn : m + m + 1 = n + 1 := by omega
        rw [hm, nsmul_add, ← add_nsmul, ← hmn, succ_nsmul]
        abel
      rw [harith] at hrec
      simpa [ladder, hpar] using hrec
    · have hrec := ladder_rep f ((n + 1) / 2) (projAdd cur cur) acc (C + C) A hhalf hcur ha
      have harith : ((n + 1) / 2) • (C + C) + A = (n + 1) • C + A := by
        obtain ⟨m, hm⟩ : ∃ m, (n + 1) / 2 = m := ⟨_, rfl⟩
        have hmn : m + m = n + 1 := by omega
        rw [hm, nsmul_add, ← add_nsmul, hmn]
      rw [harith] at hrec
      simpa [ladder, hpar] using hrec

/-! ## Reading a scalar multiple off the ladder

The three lemmas below are the interface. Given a projective representative of `P`, a fact of the
form `n • P = Q` or `n • P ≠ 0` reduces to comparing concrete field elements. -/

/-- `n • P` computed projectively. -/
def smulProj (f n : Nat) (t : Proj) : Proj := ladder f n t projZero

theorem smulProj_rep {f n : Nat} {t : Proj} {P : Point Ed25519} (hn : n < 2^f) (ht : Rep t P) :
    Rep (smulProj f n t) (n • P) := by
  simpa [smulProj] using ladder_rep f n t projZero P 0 hn ht rep_projZero

/-- **`n • P = Q` from two `decide`s.** Both hypotheses compare concrete field elements, so
`by decide` discharges them. -/
theorem eq_of_smulProj {f n : Nat} {t : Proj} {P Q : Point Ed25519} (hn : n < 2^f) (ht : Rep t P)
    (hx : (smulProj f n t).1 = Q.x * (smulProj f n t).2.2)
    (hy : (smulProj f n t).2.1 = Q.y * (smulProj f n t).2.2) :
    n • P = Q := by
  obtain ⟨hZ, hX, hY⟩ := smulProj_rep hn ht
  exact Point.ext (mul_right_cancel₀ hZ (hX.symm.trans hx))
    (mul_right_cancel₀ hZ (hY.symm.trans hy))

/-- **`n • P ≠ 0` from one `decide` on `X`.** If `n • P` were the identity its projective `X` would
vanish, so a non-zero computed `X` rules it out.

Info: this test is not always available. The identity `(0, 1)` and the order-two point `(0, -1)`
both have `x = 0`, so for a `2`-torsion result `X` vanishes too and this says nothing. Use
`ne_zero_of_smulProj_y` there. -/
theorem ne_zero_of_smulProj {f n : Nat} {t : Proj} {P : Point Ed25519} (hn : n < 2^f)
    (ht : Rep t P) (hx : (smulProj f n t).1 ≠ 0) :
    n • P ≠ 0 := by
  obtain ⟨_, hX, _⟩ := smulProj_rep hn ht
  intro hzero
  exact hx (by rw [hX, hzero, zero_x, zero_mul])

/-- **`n • P ≠ 0` from one `decide` on `Y` against `Z`.** The identity has `y = 1`, so `Y = Z`;
`Y ≠ Z` therefore rules it out. This test always works, including on `2`-torsion. -/
theorem ne_zero_of_smulProj_y {f n : Nat} {t : Proj} {P : Point Ed25519} (hn : n < 2^f)
    (ht : Rep t P) (hy : (smulProj f n t).2.1 ≠ (smulProj f n t).2.2) :
    n • P ≠ 0 := by
  obtain ⟨_, _, hY⟩ := smulProj_rep hn ht
  intro hzero
  exact hy (by rw [hY, hzero, zero_y, one_mul])

end Edwards

end Solanalib.Math.Curve25519Dalek
