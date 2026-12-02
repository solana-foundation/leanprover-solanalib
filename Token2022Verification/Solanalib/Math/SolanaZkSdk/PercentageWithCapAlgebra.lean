import Solanalib.Math.Curve25519Dalek.Ristretto.Group
import Solanalib.Math.SolanaZkSdk.Vandermonde

/-!
# Percentage-with-cap equations and honest data

The documented equations, witness predicates and branchwise completeness proofs reuse
the existing percentage-with-cap mathematics.
The folded equation preserves the negative sign on the max residual in the Rust verifier.

The honest predicates contain only witness and response formulas. They quantify over every
nonce, including zero, and make no sampling or constructor claim. The source guards remain
separate: honest equations always hold, but the unchanged verifier rejects honest data whenever
one of the six guarded points is zero. No independence of the two generators is assumed.
-/

namespace Solanalib.Math.SolanaZkSdk.PercentageWithCap

open Curve25519Dalek

variable (Gp Hp : Edwards.RistrettoGroup)

/-- The documented OR-composition equations use equality sub-challenge `c - cmax`. -/
def accepts (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed : ZMod L) : Prop :=
  Ymax = zmax • Hp - cmax • (Cmax - m • Gp) ∧
  Ydelta = zx • Gp + zdelta • Hp - (c - cmax) • Cdelta ∧
  Yclaimed = zx • Gp + zclaimed • Hp - (c - cmax) • Cclaimed

/-- The max residual is right-hand side minus announcement. -/
def residualMax (Cmax : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax : Edwards.RistrettoGroup) (cmax zmax : ZMod L) : Edwards.RistrettoGroup :=
  zmax • Hp - cmax • (Cmax - m • Gp) - Ymax

/-- The delta residual is right-hand side minus announcement. -/
def residualDelta (Cdelta Ydelta : Edwards.RistrettoGroup)
    (c cmax zx zdelta : ZMod L) : Edwards.RistrettoGroup :=
  zx • Gp + zdelta • Hp - (c - cmax) • Cdelta - Ydelta

/-- The claimed residual is right-hand side minus announcement. -/
def residualClaimed (Cclaimed Yclaimed : Edwards.RistrettoGroup)
    (c cmax zx zclaimed : ZMod L) : Edwards.RistrettoGroup :=
  zx • Gp + zclaimed • Hp - (c - cmax) • Cclaimed - Yclaimed

/-- The source fold negates the max residual and uses weights `w` and `w^2` on the others. -/
def folded (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed w : ZMod L) : Edwards.RistrettoGroup :=
  -residualMax Gp Hp Cmax m Ymax cmax zmax +
    w • residualDelta Gp Hp Cdelta Ydelta c cmax zx zdelta +
    w^2 • residualClaimed Gp Hp Cclaimed Yclaimed c cmax zx zclaimed

/-- The documented equations hold exactly when the three residuals vanish. -/
theorem accepts_iff_residuals
    (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed ↔
      residualMax Gp Hp Cmax m Ymax cmax zmax = 0 ∧
      residualDelta Gp Hp Cdelta Ydelta c cmax zx zdelta = 0 ∧
      residualClaimed Gp Hp Cclaimed Yclaimed c cmax zx zclaimed = 0 := by
  simp only [accepts, residualMax, residualDelta, residualClaimed, sub_eq_zero]
  constructor <;> rintro ⟨hmax, hdelta, hclaimed⟩ <;>
    exact ⟨hmax.symm, hdelta.symm, hclaimed.symm⟩

/-- Every documented equation implies the folded equation, including at weight zero. -/
theorem folded_of_accepts
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed : ZMod L}
    (h : accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed) (w : ZMod L) :
    folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed w = 0 := by
  obtain ⟨hmax, hdelta, hclaimed⟩ :=
    (accepts_iff_residuals Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed).mp h
  simp only [folded, hmax, hdelta, hclaimed, neg_zero, smul_zero, add_zero]

/-- Three folds at distinct weights recover the documented equations. All other inputs,
including the primary and max sub-challenges, stay fixed. A weight may be zero. -/
theorem accepts_of_three_folds
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed w1 w2 w3 : ZMod L}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (h1 : folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed w1 = 0)
    (h2 : folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed w2 = 0)
    (h3 : folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed w3 = 0) :
    accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed := by
  have h1' := h1
  have h2' := h2
  have h3' := h3
  simp only [folded, pow_two] at h1' h2' h3'
  obtain ⟨hmax, hdelta, hclaimed⟩ := vandermonde3 h12 h13 h23 h1' h2' h3'
  apply (accepts_iff_residuals Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
    c cmax zmax zx zdelta zclaimed).mpr
  exact ⟨neg_eq_zero.mp hmax, hdelta, hclaimed⟩

/-- The documented equations and three distinct-weight folded checks are equivalent.
No nonzero restriction is imposed on either challenge or any folding weight. -/
theorem accepts_iff_three_folds
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed w1 w2 w3 : ZMod L}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) :
    accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed ↔
      folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed w1 = 0 ∧
      folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed w2 = 0 ∧
      folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed w3 = 0 := by
  constructor
  · intro h
    exact ⟨folded_of_accepts Gp Hp h w1, folded_of_accepts Gp Hp h w2,
      folded_of_accepts Gp Hp h w3⟩
  · rintro ⟨h1, h2, h3⟩
    exact accepts_of_three_folds Gp Hp h12 h13 h23 h1 h2 h3

/-- The exact source identity guards, separate from algebraic witness conditions. -/
def guards (Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup) : Prop :=
  Cmax ≠ 0 ∧ Cdelta ≠ 0 ∧ Cclaimed ≠ 0 ∧ Ymax ≠ 0 ∧ Ydelta ≠ 0 ∧ Yclaimed ≠ 0

/-- The mathematical source check at one weight. The direct bridge additionally accounts for
encoding, scalar operations and transcript state. A single fold may have cancellation. -/
def guardedFold (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed w : ZMod L) : Prop :=
  guards Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed ∧
    folded Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed w = 0

/-- Once the documented equations hold, the mathematical source check is equivalent to its
six guards. This is not a claim that arbitrary honest data satisfy those guards. -/
theorem guardedFold_iff_of_accepts
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed : ZMod L}
    (h : accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed) (w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed w ↔
      guards Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed := by
  exact and_iff_left (folded_of_accepts Gp Hp h w)

/-- Max-branch algebraic completeness permits every real nonce and simulated scalar. -/
theorem completeness_max
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp)
    {cmax ymax zx zdelta zclaimed ceq : ZMod L} :
    accepts Gp Hp Cmax Cdelta Cclaimed m
      (ymax • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
      (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
      (cmax + ceq) cmax (ymax + cmax * rp) zx zdelta zclaimed := by
  simp [accepts, hmax]
  module

/-- Equality-branch algebraic completeness permits every nonce, including zero or cancellation
in a nonce commitment, and every simulated max response and sub-challenge. -/
theorem completeness_eq
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m x rd rc : ZMod L}
    (hd : Cdelta = x • Gp + rd • Hp) (hc : Cclaimed = x • Gp + rc • Hp)
    {cmax zmax yx ydelta yclaimed ceq : ZMod L} :
    accepts Gp Hp Cmax Cdelta Cclaimed m
      (zmax • Hp - cmax • (Cmax - m • Gp))
      (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
      (cmax + ceq) cmax zmax (yx + ceq * x) (ydelta + ceq * rd)
      (yclaimed + ceq * rc) := by
  simp [accepts, hd, hc]
  split_ands <;> module

/-- The max branch computes `cmax = c - ceq` after observing the primary challenge, exactly as
the source prover helper does. This is algebraic completeness for every observed challenge. -/
theorem completeness_max_at_challenge
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp) (c ceq ymax zx zdelta zclaimed : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m
      (ymax • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
      (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
      c (c - ceq) (ymax + (c - ceq) * rp) zx zdelta zclaimed := by
  simpa using completeness_max Gp Hp hmax (cmax := c - ceq) (ceq := ceq)
    (ymax := ymax) (zx := zx) (zdelta := zdelta) (zclaimed := zclaimed)

/-- The equality branch computes `ceq = c - cmax` after observing the primary challenge.
Neither challenge is required to be nonzero. -/
theorem completeness_eq_at_challenge
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m x rd rc : ZMod L}
    (hd : Cdelta = x • Gp + rd • Hp) (hc : Cclaimed = x • Gp + rc • Hp)
    (c cmax zmax yx ydelta yclaimed : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m
      (zmax • Hp - cmax • (Cmax - m • Gp))
      (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
      c cmax zmax (yx + (c - cmax) * x) (ydelta + (c - cmax) * rd)
      (yclaimed + (c - cmax) * rc) := by
  simpa using completeness_eq Gp Hp (m := m) hd hc (cmax := cmax)
    (zmax := zmax) (yx := yx) (ydelta := ydelta) (yclaimed := yclaimed) (ceq := c - cmax)

/-- The max-branch honest shape contains a cap opening, nonce, simulator equations and
Schnorr response. There are no identity guards or nonzero nonce requirements. -/
def HonestMax (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed : ZMod L) : Prop :=
  ∃ rp ceq ymax : ZMod L,
    Cmax = m • Gp + rp • Hp ∧ Ymax = ymax • Hp ∧
    Ydelta = zx • Gp + zdelta • Hp - ceq • Cdelta ∧
    Yclaimed = zx • Gp + zclaimed • Hp - ceq • Cclaimed ∧
    c = cmax + ceq ∧ zmax = ymax + cmax * rp

/-- The equality-branch honest shape contains shared-value openings, real nonce and response
formulas and a simulated max announcement. There are no identity guards. -/
def HonestEq (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed : ZMod L) : Prop :=
  ∃ x rd rc ceq yx ydelta yclaimed : ZMod L,
    Cdelta = x • Gp + rd • Hp ∧ Cclaimed = x • Gp + rc • Hp ∧
    Ymax = zmax • Hp - cmax • (Cmax - m • Gp) ∧
    Ydelta = yx • Gp + ydelta • Hp ∧ Yclaimed = yx • Gp + yclaimed • Hp ∧
    c = cmax + ceq ∧ zx = yx + ceq * x ∧
    zdelta = ydelta + ceq * rd ∧ zclaimed = yclaimed + ceq * rc

/-- Either honest branch is admitted, with no restrictions on the nonces. This algebraic
union does not assert that the numeric branch-selection policy was followed. -/
def Honest (Cmax Cdelta Cclaimed : Edwards.RistrettoGroup) (m : ZMod L)
    (Ymax Ydelta Yclaimed : Edwards.RistrettoGroup)
    (c cmax zmax zx zdelta zclaimed : ZMod L) : Prop :=
  HonestMax Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed ∨
    HonestEq Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed

/-- The max shape is exactly the documented equations together with a cap opening. -/
theorem honestMax_iff
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed : ZMod L} :
    HonestMax Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed ↔
      accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed ∧ ∃ rp : ZMod L, Cmax = m • Gp + rp • Hp := by
  constructor
  · rintro ⟨rp, ceq, ymax, hmax, hYmax, hYdelta, hYclaimed, hc, hzmax⟩
    refine ⟨⟨?_, ?_, ?_⟩, rp, hmax⟩
    · rw [hYmax, hzmax, hmax]
      module
    · rw [hYdelta, hc]
      module
    · rw [hYclaimed, hc]
      module
  · rintro ⟨⟨h1, h2, h3⟩, rp, hmax⟩
    refine ⟨rp, c - cmax, zmax - cmax * rp, hmax, ?_, h2, h3, by ring, by ring⟩
    rw [hmax] at h1
    rw [h1]
    module

/-- The equality shape is exactly the documented equations together with shared-value
openings. No cap-opening witness is required for this branch. -/
theorem honestEq_iff
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed : ZMod L} :
    HonestEq Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed ↔
      accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed ∧
      ∃ x rd rc : ZMod L, Cdelta = x • Gp + rd • Hp ∧ Cclaimed = x • Gp + rc • Hp := by
  constructor
  · rintro ⟨x, rd, rc, ceq, yx, ydelta, yclaimed,
      hd, hcl, hYmax, hYdelta, hYclaimed, hc, hzx, hzdelta, hzclaimed⟩
    refine ⟨⟨hYmax, ?_, ?_⟩, x, rd, rc, hd, hcl⟩
    · rw [hYdelta, hzx, hzdelta, hd, hc]
      module
    · rw [hYclaimed, hzx, hzclaimed, hcl, hc]
      module
  · rintro ⟨⟨h1, h2, h3⟩, x, rd, rc, hd, hcl⟩
    refine ⟨x, rd, rc, c - cmax, zx - (c - cmax) * x,
      zdelta - (c - cmax) * rd, zclaimed - (c - cmax) * rc,
      hd, hcl, h1, ?_, ?_, by ring, by ring, by ring, by ring⟩
    · rw [hd] at h2
      rw [h2]
      module
    · rw [hcl] at h3
      rw [h3]
      module

/-- Every honest shape satisfies the documented algebra, without guard assumptions. -/
theorem honest_accepts
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed : ZMod L}
    (h : Honest Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed) :
    accepts Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed := by
  rcases h with h | h
  · exact ((honestMax_iff Gp Hp).mp h).1
  · exact ((honestEq_iff Gp Hp).mp h).1

/-- Honest algebra discharges the fold, leaving exactly the source identity conditions. -/
theorem honest_guardedFold_iff
    {Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed : Edwards.RistrettoGroup}
    {m c cmax zmax zx zdelta zclaimed : ZMod L}
    (h : Honest Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
      c cmax zmax zx zdelta zclaimed) (w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m Ymax Ydelta Yclaimed
        c cmax zmax zx zdelta zclaimed w ↔
      guards Cmax Cdelta Cclaimed Ymax Ydelta Yclaimed :=
  guardedFold_iff_of_accepts Gp Hp (honest_accepts Gp Hp h) w

/-- Max-branch acceptance is characterized by the actual commitment and announcement
expressions. Simulated announcements may vanish even when the real nonce is nonzero. -/
theorem max_guardedFold_iff
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp)
    (cmax ymax zx zdelta zclaimed ceq w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (ymax • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
        (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
        (cmax + ceq) cmax (ymax + cmax * rp) zx zdelta zclaimed w ↔
      Cmax ≠ 0 ∧ Cdelta ≠ 0 ∧ Cclaimed ≠ 0 ∧ ymax • Hp ≠ 0 ∧
      zx • Gp + zdelta • Hp - ceq • Cdelta ≠ 0 ∧
      zx • Gp + zclaimed • Hp - ceq • Cclaimed ≠ 0 :=
  guardedFold_iff_of_accepts Gp Hp (completeness_max Gp Hp hmax) w

/-- Equality-branch acceptance uses nonzero point sums, rather than individual nonzero nonce
requirements. The simulated max announcement also remains an exact point expression. -/
theorem eq_guardedFold_iff
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m x rd rc : ZMod L}
    (hd : Cdelta = x • Gp + rd • Hp) (hc : Cclaimed = x • Gp + rc • Hp)
    (cmax zmax yx ydelta yclaimed ceq w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (zmax • Hp - cmax • (Cmax - m • Gp))
        (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
        (cmax + ceq) cmax zmax (yx + ceq * x) (ydelta + ceq * rd)
        (yclaimed + ceq * rc) w ↔
      Cmax ≠ 0 ∧ Cdelta ≠ 0 ∧ Cclaimed ≠ 0 ∧
      zmax • Hp - cmax • (Cmax - m • Gp) ≠ 0 ∧
      yx • Gp + ydelta • Hp ≠ 0 ∧ yx • Gp + yclaimed • Hp ≠ 0 :=
  guardedFold_iff_of_accepts Gp Hp (completeness_eq Gp Hp hd hc) w

/-- Exact max-branch conditions at the observed primary challenge. The max sub-challenge is
computed by subtraction and no nonce or challenge is excluded in the theorem premises. -/
theorem max_at_challenge_guardedFold_iff
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp) (c ceq ymax zx zdelta zclaimed w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (ymax • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
        (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
        c (c - ceq) (ymax + (c - ceq) * rp) zx zdelta zclaimed w ↔
      Cmax ≠ 0 ∧ Cdelta ≠ 0 ∧ Cclaimed ≠ 0 ∧ ymax • Hp ≠ 0 ∧
      zx • Gp + zdelta • Hp - ceq • Cdelta ≠ 0 ∧
      zx • Gp + zclaimed • Hp - ceq • Cclaimed ≠ 0 :=
  guardedFold_iff_of_accepts Gp Hp
    (completeness_max_at_challenge Gp Hp hmax c ceq ymax zx zdelta zclaimed) w

/-- On a nonzero base the real max-announcement guard means exactly `ymax ≠ 0`. This
condition appears in the conclusion, exposing the honest zero-nonce completeness gap. -/
theorem max_at_challenge_guardedFold_iff_of_nonzero_base
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp) (hH : Hp ≠ 0)
    (c ceq ymax zx zdelta zclaimed w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (ymax • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
        (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
        c (c - ceq) (ymax + (c - ceq) * rp) zx zdelta zclaimed w ↔
      Cmax ≠ 0 ∧ Cdelta ≠ 0 ∧ Cclaimed ≠ 0 ∧ ymax ≠ 0 ∧
      zx • Gp + zdelta • Hp - ceq • Cdelta ≠ 0 ∧
      zx • Gp + zclaimed • Hp - ceq • Cclaimed ≠ 0 := by
  simpa only [ne_eq, smul_eq_zero, hH, or_false] using
    max_at_challenge_guardedFold_iff Gp Hp hmax c ceq ymax zx zdelta zclaimed w

/-- Exact equality-branch conditions at the observed primary challenge. Cancellation in a
real announcement or in the simulated max announcement is retained in these expressions. -/
theorem eq_at_challenge_guardedFold_iff
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m x rd rc : ZMod L}
    (hd : Cdelta = x • Gp + rd • Hp) (hc : Cclaimed = x • Gp + rc • Hp)
    (c cmax zmax yx ydelta yclaimed w : ZMod L) :
    guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (zmax • Hp - cmax • (Cmax - m • Gp))
        (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
        c cmax zmax (yx + (c - cmax) * x) (ydelta + (c - cmax) * rd)
        (yclaimed + (c - cmax) * rc) w ↔
      Cmax ≠ 0 ∧ Cdelta ≠ 0 ∧ Cclaimed ≠ 0 ∧
      zmax • Hp - cmax • (Cmax - m • Gp) ≠ 0 ∧
      yx • Gp + ydelta • Hp ≠ 0 ∧ yx • Gp + yclaimed • Hp ≠ 0 :=
  guardedFold_iff_of_accepts Gp Hp
    (completeness_eq_at_challenge Gp Hp hd hc c cmax zmax yx ydelta yclaimed) w

/-- A zero max nonce satisfies the honest equations but fails the source identity guards. -/
theorem max_zero_nonce_rejected
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp) (cmax zx zdelta zclaimed ceq w : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m
        ((0 : ZMod L) • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
        (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
        (cmax + ceq) cmax (0 + cmax * rp) zx zdelta zclaimed ∧
      ¬guardedFold Gp Hp Cmax Cdelta Cclaimed m
        ((0 : ZMod L) • Hp) (zx • Gp + zdelta • Hp - ceq • Cdelta)
        (zx • Gp + zclaimed • Hp - ceq • Cclaimed)
        (cmax + ceq) cmax (0 + cmax * rp) zx zdelta zclaimed w := by
  refine ⟨completeness_max Gp Hp hmax, ?_⟩
  simp only [guardedFold, guards, zero_smul, ne_eq, not_true_eq_false, and_false,
    false_and, not_false_eq_true]

/-- A zero simulated delta announcement also rejects a max proof, independently of the
real max nonce. No scalar guard in the source prevents this case. -/
theorem max_zero_simulated_delta_rejected
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m rp : ZMod L}
    (hmax : Cmax = m • Gp + rp • Hp) (cmax ymax zclaimed w : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m
        (ymax • Hp) 0 (zclaimed • Hp)
        cmax cmax (ymax + cmax * rp) 0 0 zclaimed ∧
      ¬guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (ymax • Hp) 0 (zclaimed • Hp)
        cmax cmax (ymax + cmax * rp) 0 0 zclaimed w := by
  constructor
  · simpa using completeness_max Gp Hp hmax
      (cmax := cmax) (ymax := ymax) (zx := 0) (zdelta := 0)
      (zclaimed := zclaimed) (ceq := 0)
  · simp [guardedFold, guards]

/-- Cancellation in a real delta announcement rejects an otherwise algebraically honest
equality proof. This covers zero nonces and nonzero nonce pairs that cancel. -/
theorem eq_delta_cancellation_rejected
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m x rd rc yx ydelta : ZMod L}
    (hd : Cdelta = x • Gp + rd • Hp) (hc : Cclaimed = x • Gp + rc • Hp)
    (hcancel : yx • Gp + ydelta • Hp = 0) (cmax zmax yclaimed ceq w : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m
        (zmax • Hp - cmax • (Cmax - m • Gp))
        (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
        (cmax + ceq) cmax zmax (yx + ceq * x) (ydelta + ceq * rd)
        (yclaimed + ceq * rc) ∧
      ¬guardedFold Gp Hp Cmax Cdelta Cclaimed m
        (zmax • Hp - cmax • (Cmax - m • Gp))
        (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
        (cmax + ceq) cmax zmax (yx + ceq * x) (ydelta + ceq * rd)
        (yclaimed + ceq * rc) w := by
  refine ⟨completeness_eq Gp Hp hd hc, ?_⟩
  simp [guardedFold, guards, hcancel]

/-- The simulated max announcement can reject equality-branch honest data independently of
the real nonces. Both the simulated response and its sub-challenge may legitimately be zero. -/
theorem eq_zero_simulated_max_rejected
    {Cmax Cdelta Cclaimed : Edwards.RistrettoGroup} {m x rd rc : ZMod L}
    (hd : Cdelta = x • Gp + rd • Hp) (hc : Cclaimed = x • Gp + rc • Hp)
    (yx ydelta yclaimed ceq w : ZMod L) :
    accepts Gp Hp Cmax Cdelta Cclaimed m 0
        (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
        ceq 0 0 (yx + ceq * x) (ydelta + ceq * rd) (yclaimed + ceq * rc) ∧
      ¬guardedFold Gp Hp Cmax Cdelta Cclaimed m 0
        (yx • Gp + ydelta • Hp) (yx • Gp + yclaimed • Hp)
        ceq 0 0 (yx + ceq * x) (ydelta + ceq * rd) (yclaimed + ceq * rc) w := by
  constructor
  · simpa using completeness_eq Gp Hp (m := m) hd hc
      (cmax := 0) (zmax := 0) (yx := yx) (ydelta := ydelta)
      (yclaimed := yclaimed) (ceq := ceq)
  · simp [guardedFold, guards]

/-- Two nonzero nonce components can cancel when the generators have a nonzero scalar
relation. No false linear-independence premise is used to exclude this case. -/
theorem nonzero_nonces_can_cancel (h : ZMod L) (hh : h ≠ 0) (hH : Hp = h • Gp) :
    ∃ yx ydelta : ZMod L, yx ≠ 0 ∧ ydelta ≠ 0 ∧ yx • Gp + ydelta • Hp = 0 := by
  refine ⟨-h, 1, neg_ne_zero.mpr hh, one_ne_zero, ?_⟩
  rw [hH]
  module

/-- Zero cap, challenges and shared response can pass every source check. Nonzero point
conditions, rather than extra nonzero scalar premises, determine acceptance. -/
theorem zero_challenges_accept (hH : Hp ≠ 0) (w : ZMod L) :
    guardedFold Gp Hp Hp Hp Hp 0 Hp Hp Hp 0 0 1 0 1 1 w := by
  have ha : accepts Gp Hp Hp Hp Hp 0 Hp Hp Hp 0 0 1 0 1 1 := by
    simp [accepts]
  exact (guardedFold_iff_of_accepts Gp Hp ha w).mpr (by simp [guards, hH])

end Solanalib.Math.SolanaZkSdk.PercentageWithCap
