module

public import Solanalib.Specs.Curve25519Dalek.LookupTable
public import Solanalib.Specs.Curve25519Dalek.ScalarRadix16

@[expose] public section

/-!
# Direct serial constant-time Straus multiplication

This is the serial radix-sixteen path of curve25519-dalek 4.1.3. It retains all sixty-four
descending columns, all eight-entry lookup scans and the source coordinate conversions.
The vectors have the equal lengths checked by the public Rust multiscalar entry point.
The returned values are modeled; the name does not assert a property of Lean execution time.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- Four source projective doublings, retaining the intermediate projective conversions. -/
def ProjectivePoint.double4 (a : ProjectivePoint) : CompletedPoint :=
  let t := a.double
  let t := t.as_projective.double
  let t := t.as_projective.double
  t.as_projective.double

/-- The source `mul_by_pow_2(4)` specialization, including its last extended conversion. -/
def EdwardsPoint.mul_by_pow_2_4 (a : EdwardsPoint) : EdwardsPoint :=
  a.as_projective.double4.as_extended

namespace ConstantTimeStraus

/-- The ascending zipped inner loop; each digit is selected by the full source scan. -/
def column {n : Nat} (digits : Vector Scalar.Radix16 n) (tables : Vector LookupTable n)
    (j : Fin 64) : (count : Nat) → count ≤ n → EdwardsPoint → EdwardsPoint
  | 0, _, q => q
  | count + 1, bounded, q =>
    let q := column digits tables j count (by omega) q
    let r := (tables[count]'(by omega)).select (digits[count]'(by omega))[j.val]
    (q.add_niels r).as_extended

/-- The source descending radix-sixteen loop. -/
def loop {n : Nat} (digits : Vector Scalar.Radix16 n) (tables : Vector LookupTable n) :
    (count : Nat) → count ≤ 64 → EdwardsPoint → EdwardsPoint
  | 0, _, q => q
  | count + 1, bounded, q =>
    let q := q.mul_by_pow_2_4
    let q := column digits tables ⟨count, by omega⟩ n (by omega) q
    loop digits tables count (by omega) q

/-- Source serial `Straus::multiscalar_mul` on the equal-length inputs used by verifiers. -/
def multiscalarMulN {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector EdwardsPoint n) : EdwardsPoint :=
  let tables := points.map LookupTable.ofPoint
  let digits := scalars.map Scalar.as_radix_16
  loop digits tables 64 (by decide) EdwardsPoint.identity

end ConstantTimeStraus

end Solanalib.Specs.Curve25519Dalek
