import Solanalib.Math.Curve25519Dalek.RistrettoEncoding
import Solanalib.Math.Curve25519Dalek.RistrettoEncodingDecode
import Solanalib.Math.Curve25519Dalek.RistrettoRoundtripGeometry

/-!
# Direct Ristretto encoding and decoding roundtrip

Encoding any valid source representation passes the actual decoder and represents
the same Ristretto class. Canonical-byte and parity guards follow from encoding;
the remaining decoder guards follow from the proved geometry. Zero and torsion
representatives are included in the theorem.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards curve25519_dalek.math

attribute [local irreducible] FieldElement51.mul FieldElement51.square FieldElement51.add
  FieldElement51.sub FieldElement51.negate FieldElement51.invsqrt fieldToField
  FieldElement51.as_bytes FieldElement51.from_bytes RistrettoPoint.compress
  RistrettoPoint.decompressStep2

private theorem pack_decoder_result (r : Bool × Bool × Bool × RistrettoPoint)
    (ok : r.1 = true) (negative : r.2.1 = false) (zero : r.2.2.1 = false) :
    r = (true, false, false, r.2.2.2) := by
  rcases r with ⟨okFlag, negativeFlag, zeroFlag, result⟩
  dsimp only at ok negative zero ⊢
  subst okFlag negativeFlag zeroFlag
  rfl

/-- The canonical and sign checks in source decoding always accept a source encoding. -/
theorem ristretto_compress_step1 {a : RistrettoPoint} (P : twoE)
    (rep : ExtendedRep a.point P.val) :
    RistrettoPoint.decompressStep1 a.compress =
        (true, false, FieldElement51.from_bytes a.compress) ∧
      fieldToField (FieldElement51.from_bytes a.compress) = compress_s P.val := by
  have encoded := ristretto_compress_value P rep
  have shortEncoding : (compress_s P.val).val < 2^255 :=
    lt_trans (compress_s P.val).val_lt (by decide)
  have value : fieldToField (FieldElement51.from_bytes a.compress) = compress_s P.val := by
    unfold fieldToField
    rw [field51_from_bytes_value, encoded, Nat.mod_eq_of_lt shortEncoding, ZMod.natCast_zmod_val]
  have canonical : FieldElement51.as_bytes (FieldElement51.from_bytes a.compress) =
      a.compress := by
    apply bytesNat_injective
    rw [field51_from_bytes_as_bytes, encoded, Nat.mod_eq_of_lt shortEncoding,
      Nat.mod_eq_of_lt (compress_s P.val).val_lt]
  have negative : FieldElement51.is_negative (FieldElement51.from_bytes a.compress) =
      false := by
    rw [field51_is_negative_value _
      (field51_bounded_mono (field51_from_bytes_bounded a.compress) (by decide)), value]
    exact is_negative_abs_edwards _
  refine ⟨?_, value⟩
  simp only [RistrettoPoint.decompressStep1, canonical, negative, beq_self_eq_true]

/-- Decompressing the actual source encoding always succeeds and preserves the quotient.
No nonidentity or successful-decoder guard is assumed. -/
theorem ristretto_decompress_compress {a : RistrettoPoint} {g : RistrettoGroup}
    (valid : RistrettoRep a g) :
    ∃ b : RistrettoPoint, RistrettoPoint.decompress a.compress = some b ∧ RistrettoRep b g := by
  obtain ⟨P, rep, rfl⟩ := valid
  have step1 := ristretto_compress_step1 P rep
  obtain ⟨Q, I, same, inverse, x_eq, y_eq, negativeT, nonzeroY⟩ :=
    compress_roundtrip_geometry P
  let s := FieldElement51.from_bytes a.compress
  have step2 := ristretto_decompress_step2_of_inverse s (field51_from_bytes_bounded a.compress)
    Q.val I (by simpa only [s, step1.2] using inverse)
    (by simpa only [s, step1.2] using x_eq)
    (by simpa only [s, step1.2] using y_eq) negativeT nonzeroY
  let b := (RistrettoPoint.decompressStep2 s).2.2.2
  have step2_eq := pack_decoder_result (RistrettoPoint.decompressStep2 s)
    step2.1 step2.2.1 step2.2.2.1
  refine ⟨b, ?_, Q, step2.2.2.2, same⟩
  unfold RistrettoPoint.decompress
  rw [step1.1]
  change (if !true || false then none else
    let (ok, negativeT, zeroY, result) := RistrettoPoint.decompressStep2 s
    if !ok || negativeT || zeroY then none else some result) = some b
  rw [step2_eq]
  rfl

end Solanalib.Math.Curve25519Dalek
