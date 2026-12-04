import Solanalib.Math.Curve25519Dalek.Ristretto.Group

/-!
# Zero-ciphertext algebra and honest guard conditions

The witness and documented equations reuse the existing zero-ciphertext mathematics.
The folded residual follows the two equations in the direct verifier.
Two distinct folding weights recover both equations; either weight may be zero.

Completeness of the documented equations holds for every nonce and challenge. The separate
guard audit derives the exact extra conditions imposed on honest data by the source verifier:
the ciphertext commitment and nonce must both be nonzero. Neither restriction is included in
the witness relation. In particular, the zero nonce remains a counterexample to unconditional
acceptance of honest data, even though it satisfies the documented equations.
-/

namespace Solanalib.Math.SolanaZkSdk.ZeroCiphertext

open Curve25519Dalek

/-- The public-key equation and decryption equation for a zero ciphertext. -/
def Witness (H P C D : Edwards.RistrettoGroup) (s : ZMod L) : Prop :=
  s • P = H ∧ s • D = C

/-- The documented verifier check, before the independent identity guards. -/
def accepts (H P C D YP YD : Edwards.RistrettoGroup) (c z : ZMod L) : Prop :=
  YP = z • P - c • H ∧ YD = z • D - c • C

/-- The two verifier residuals combined using the transcript weight. -/
def folded (H P C D YP YD : Edwards.RistrettoGroup) (c z w : ZMod L) :
    Edwards.RistrettoGroup :=
  (z • P - c • H - YP) + w • (z • D - c • C - YD)

/-- The source identity guards on decoded points; `YD` is deliberately unrestricted. -/
def Guards (P C D YP : Edwards.RistrettoGroup) : Prop :=
  P ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ YP ≠ 0

/-- The documented equations hold for every honest nonce and challenge, including zero. -/
theorem completeness (H P C D : Edwards.RistrettoGroup) (s : ZMod L)
    (hw : Witness H P C D s) (c y : ZMod L) :
    accepts H P C D (y • P) (y • D) c (c * s + y) := by
  obtain ⟨hP, hD⟩ := hw
  refine ⟨?_, ?_⟩
  · rw [← hP]
    module
  · rw [← hD]
    module

/-- The documented equations make the folded check vanish at every weight. -/
theorem folded_eq_zero_of_accepts (H P C D YP YD : Edwards.RistrettoGroup)
    (c z : ZMod L) (h : accepts H P C D YP YD c z) (w : ZMod L) :
    folded H P C D YP YD c z w = 0 := by
  simp only [folded, ← h.1, ← h.2, sub_self, smul_zero, add_zero]

/-- Two distinct weights with the same proof and challenge recover the documented equations.
No condition requires either weight or the challenge to be nonzero. -/
theorem accepts_of_folded_eq_zero (H P C D YP YD : Edwards.RistrettoGroup)
    (c z w w' : ZMod L) (hne : w ≠ w')
    (hf : folded H P C D YP YD c z w = 0)
    (hf' : folded H P C D YP YD c z w' = 0) :
    accepts H P C D YP YD c z := by
  let RP := z • P - c • H - YP
  let RD := z • D - c • C - YD
  change RP + w • RD = 0 at hf
  change RP + w' • RD = 0 at hf'
  have hdiff : (w - w') • RD = 0 := by
    calc
      (w - w') • RD = (RP + w • RD) - (RP + w' • RD) := by module
      _ = 0 := by rw [hf, hf', sub_self]
  have hD : RD = 0 := (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hP : RP = 0 := by simpa only [hD, smul_zero, add_zero] using hf
  exact ⟨(sub_eq_zero.mp hP).symm, (sub_eq_zero.mp hD).symm⟩

/-- The extractor for two accepting transcripts with distinct challenges. -/
def extract (c c' z z' : ZMod L) : ZMod L :=
  (z - z') / (c - c')

/-- Shared announcements at distinct challenges determine a witness for the zero ciphertext. -/
theorem special_soundness (H P C D YP YD : Edwards.RistrettoGroup)
    (c c' z z' : ZMod L) (hne : c ≠ c')
    (h : accepts H P C D YP YD c z) (h' : accepts H P C D YP YD c' z') :
    Witness H P C D (extract c c' z z') := by
  simp only [extract, Witness]
  obtain ⟨hP, hD⟩ := h
  obtain ⟨hP', hD'⟩ := h'
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have eP : z • P - c • H = z' • P - c' • H := hP.symm.trans hP'
  have eD : z • D - c • C = z' • D - c' • C := hD.symm.trans hD'
  have kP : (z - z') • P = (c - c') • H := by
    linear_combination (norm := module) eP
  have kD : (z - z') • D = (c - c') • C := by
    linear_combination (norm := module) eD
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv, mul_comm, mul_smul, kP, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
  · rw [div_eq_mul_inv, mul_comm, mul_smul, kD, ← mul_smul, inv_mul_cancel₀ hd, one_smul]

/-- A witness on a nonzero base forces the public key to be nonzero. -/
theorem witness_public_key_ne_zero (H P C D : Edwards.RistrettoGroup) (s : ZMod L)
    (hH : H ≠ 0) (hw : Witness H P C D s) : P ≠ 0 := by
  intro hP
  apply hH
  rw [← hw.1, hP, smul_zero]

/-- A witness on a nonzero base forces the secret to be nonzero. -/
theorem witness_scalar_ne_zero (H P C D : Edwards.RistrettoGroup) (s : ZMod L)
    (hH : H ≠ 0) (hw : Witness H P C D s) : s ≠ 0 := by
  intro hs
  apply hH
  rw [← hw.1, hs, zero_smul]

/-- Under the witness equations, a zero commitment is equivalent to a zero handle. -/
theorem witness_commitment_eq_zero_iff (H P C D : Edwards.RistrettoGroup) (s : ZMod L)
    (hH : H ≠ 0) (hw : Witness H P C D s) : C = 0 ↔ D = 0 := by
  rw [← hw.2, smul_eq_zero]
  simp only [witness_scalar_ne_zero H P C D s hH hw, false_or]

/-- The honest identity guards hold exactly when the commitment and nonce are nonzero.
The public-key and handle guards are derived from the witness, rather than added as premises. -/
theorem honest_guards_iff (H P C D : Edwards.RistrettoGroup) (s y : ZMod L)
    (hH : H ≠ 0) (hw : Witness H P C D s) :
    Guards P C D (y • P) ↔ C ≠ 0 ∧ y ≠ 0 := by
  have hP := witness_public_key_ne_zero H P C D s hH hw
  have hCD := witness_commitment_eq_zero_iff H P C D s hH hw
  constructor
  · rintro ⟨_, hC, _, hyP⟩
    exact ⟨hC, (smul_ne_zero_iff.mp hyP).1⟩
  · rintro ⟨hC, hy⟩
    exact ⟨hP, hC, fun hD => hC (hCD.mpr hD), smul_ne_zero_iff.mpr ⟨hy, hP⟩⟩

/-- For a zero-value encryption, the commitment guard is precisely a nonzero opening. -/
theorem honest_opening_guards_iff (H P C D : Edwards.RistrettoGroup) (s y r : ZMod L)
    (hH : H ≠ 0) (hw : Witness H P C D s) (hC : C = r • H) :
    Guards P C D (y • P) ↔ r ≠ 0 ∧ y ≠ 0 := by
  rw [honest_guards_iff H P C D s y hH hw, hC]
  constructor
  · rintro ⟨hrH, hy⟩
    exact ⟨(smul_ne_zero_iff.mp hrH).1, hy⟩
  · rintro ⟨hr, hy⟩
    exact ⟨smul_ne_zero_iff.mpr ⟨hr, hH⟩, hy⟩

/-- The documented equations and all identity guards give an exact honest-data criterion.
This is conditional completeness; the witness itself permits zero nonces and commitments. -/
theorem honest_algebra_and_guards_iff (H P C D : Edwards.RistrettoGroup)
    (s c y : ZMod L) (hH : H ≠ 0) (hw : Witness H P C D s) :
    (accepts H P C D (y • P) (y • D) c (c * s + y) ∧ Guards P C D (y • P)) ↔
      C ≠ 0 ∧ y ≠ 0 := by
  rw [and_iff_right (completeness H P C D s hw c y)]
  exact honest_guards_iff H P C D s y hH hw

/-- A zero nonce always fails the announcement guard, with no restriction on the public data. -/
theorem zero_nonce_fails_guards (P C D : Edwards.RistrettoGroup) :
    ¬Guards P C D ((0 : ZMod L) • P) := by
  simp only [Guards, zero_smul, ne_eq, not_true_eq_false, and_false, not_false_eq_true]

/-- A zero opening always fails the commitment guard, with no restriction on the nonce. -/
theorem zero_opening_fails_guards (H P D : Edwards.RistrettoGroup) (y : ZMod L) :
    ¬Guards P ((0 : ZMod L) • H) D (y • P) := by
  simp only [Guards, zero_smul, ne_eq, not_true_eq_false, false_and, and_false,
    not_false_eq_true]

/-- Honest zero-nonce data satisfies the documented equations and fails the identity guards.
Thus algebraic completeness does not imply unrestricted source-verifier completeness. -/
theorem zero_nonce_completeness_gap (H P C D : Edwards.RistrettoGroup) (s c : ZMod L)
    (hw : Witness H P C D s) :
    accepts H P C D ((0 : ZMod L) • P) ((0 : ZMod L) • D) c (c * s + 0) ∧
      ¬Guards P C D ((0 : ZMod L) • P) :=
  ⟨completeness H P C D s hw c 0, zero_nonce_fails_guards P C D⟩

end Solanalib.Math.SolanaZkSdk.ZeroCiphertext
