import Solanalib.Math.Curve25519Dalek.Ristretto.Group

/-!
# Ciphertext-ciphertext equality

The witness `(s, x, r)` relates two ElGamal ciphertexts to the same scalar value. The first
ciphertext uses the secret `s`; the second uses the opening `r`. The acceptance predicate
contains the key equation, both commitment equations and the second handle equation.
The completeness theorem substitutes the prover formulas for every challenge. The implementation
guards and transcript correspondence are treated in the direct verifier bridge.
-/

namespace Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality

open Curve25519Dalek

/-! The field and the group are the deployed ones, written out: `ZMod L` is
𝔽_ℓ for `ℓ = 2^252 + 27742317777372353535851937790883648493`, and `Edwards.RistrettoGroup` is the
Ristretto quotient of Curve25519, which the reused Ristretto group development proves has order
exactly `ℓ`. -/

-- Public generators (`G`, `H`).
variable (Gp Hp : Edwards.RistrettoGroup)

/-- **The witness decrypts the first ciphertext and opens the second at the same value.**
The relation also constrains the first public key and the second decryption handle. -/
def R (Pf Df Ps Cf Cs Ds : Edwards.RistrettoGroup) (s x r : ZMod L) : Prop :=
  s • Pf = Hp ∧ Cf = x • Gp + s • Df ∧ Cs = x • Gp + r • Hp ∧ Ds = r • Ps

/-- **The acceptance predicate contains the documented equations.** The announcements are
`Y0` through `Y3`; the responses share the challenge `c`. -/
def accepts (Pf Df Ps Cf Cs Ds Y0 Y1 Y2 Y3 : Edwards.RistrettoGroup) (c zs zx zr : ZMod L) : Prop :=
  Y0 = zs • Pf - c • Hp ∧
  Y1 = zx • Gp + zs • Df - c • Cf ∧
  Y2 = zx • Gp + zr • Hp - c • Cs ∧
  Y3 = zr • Ps - c • Ds

/-- **The extractor computes the secret, value and opening by response difference quotients.** -/
def extract (c c' zs zx zr zs' zx' zr' : ZMod L) : ZMod L × ZMod L × ZMod L :=
  ((zs - zs') / (c - c'), (zx - zx') / (c - c'), (zr - zr') / (c - c'))

/-- **Shared announcements and distinct challenges determine a witness for both ciphertexts.**
The result uses the same extracted value in both ciphertext equations. -/
theorem special_soundness
  (Pf Df Ps Cf Cs Ds Y0 Y1 Y2 Y3 : Edwards.RistrettoGroup) (c c' zs zx zr zs' zx' zr' : ZMod L)
  (hne : c ≠ c')
  (h  : accepts Gp Hp Pf Df Ps Cf Cs Ds Y0 Y1 Y2 Y3 c  zs  zx  zr)
  (h' : accepts Gp Hp Pf Df Ps Cf Cs Ds Y0 Y1 Y2 Y3 c' zs' zx' zr')
:
  R Gp Hp Pf Df Ps Cf Cs Ds
    (extract c c' zs zx zr zs' zx' zr').1
    (extract c c' zs zx zr zs' zx' zr').2.1
    (extract c c' zs zx zr zs' zx' zr').2.2
:= by
  simp only [extract]
  obtain ⟨hY0, hY1, hY2, hY3⟩ := h
  obtain ⟨hY0', hY1', hY2', hY3'⟩ := h'
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have e0 : zs • Pf - c • Hp = zs' • Pf - c' • Hp := hY0.symm.trans hY0'
  have e1 : zx • Gp + zs • Df - c • Cf = zx' • Gp + zs' • Df - c' • Cf := hY1.symm.trans hY1'
  have e2 : zx • Gp + zr • Hp - c • Cs = zx' • Gp + zr' • Hp - c' • Cs := hY2.symm.trans hY2'
  have e3 : zr • Ps - c • Ds = zr' • Ps - c' • Ds := hY3.symm.trans hY3'
  have k0 : (zs - zs') • Pf = (c - c') • Hp := by linear_combination (norm := module) e0
  have k1 : (zx - zx') • Gp + (zs - zs') • Df = (c - c') • Cf := by
    linear_combination (norm := module) e1
  have k2 : (zx - zx') • Gp + (zr - zr') • Hp = (c - c') • Cs := by
    linear_combination (norm := module) e2
  have k3 : (zr - zr') • Ps = (c - c') • Ds := by linear_combination (norm := module) e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- s • Pf = H
    rw [div_eq_mul_inv, mul_comm, mul_smul, k0, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
  · -- Cf = x • G + s • Df
    have hCf : Cf = (c - c')⁻¹ • ((zx - zx') • Gp + (zs - zs') • Df) := by
      rw [k1, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [hCf]; match_scalars <;> ring
  · -- Cs = x • G + r • H
    have hCs : Cs = (c - c')⁻¹ • ((zx - zx') • Gp + (zr - zr') • Hp) := by
      rw [k2, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [hCs]; match_scalars <;> ring
  · -- Ds = r • Ps
    have hDs : Ds = (c - c')⁻¹ • ((zr - zr') • Ps) := by
      rw [k3, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [hDs]
    match_scalars
    ring

/-- **The prover formulas satisfy every acceptance equation for every challenge.** The witness
relation supplies the key, ciphertext and handle equations. -/
theorem completeness
  (Pf Df Ps Cf Cs Ds : Edwards.RistrettoGroup) (s x r : ZMod L)
  (hw : R Gp Hp Pf Df Ps Cf Cs Ds s x r)
  (c ys yx yr : ZMod L)
:
  accepts Gp Hp Pf Df Ps Cf Cs Ds
    (ys • Pf) (yx • Gp + ys • Df) (yx • Gp + yr • Hp) (yr • Ps)
    c (c * s + ys) (c * x + yx) (c * r + yr)
:= by
  obtain ⟨hs, hCf, hCs, hDs⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hs]; module
  · rw [hCf]; module
  · rw [hCs]; module
  · rw [hDs]; module

end Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality
