module

public import Solanalib.Specs.Curve25519Dalek.Straus

@[expose] public section

/-!
# Direct serial variable-time Straus multiplication

This generalizes the existing three-term entry point without changing it. Both input vectors
have the same length, as they do at the sigma-verifier call sites. The implementation retains
the source width-five recoding, lookup tables, ascending zipped input order and all 256
descending columns from the serial `straus.rs` implementation in curve25519-dalek 4.1.3.

The backend dispatch chooses this path only for short variable-time calls. That selection is
a property of the Rust call site, not a precondition of the arithmetic performed here.
-/

namespace Solanalib.Specs.Curve25519Dalek.Straus

/-- The first `count` zipped iterations, evaluated in ascending input order. -/
def columnPrefixN {n : Nat} (nafs : Vector Scalar.Naf5 n)
    (tables : Vector NafLookupTable5 n) (i : Fin 256) :
    (count : Nat) → count ≤ n → CompletedPoint → CompletedPoint
  | 0, _, t => t
  | count + 1, bounded, t =>
    let t := columnPrefixN nafs tables i count (by omega) t
    addDigit t tables[count] nafs[count][i.val]

/-- One source column, retaining ascending input order. -/
def columnN {n : Nat} (nafs : Vector Scalar.Naf5 n)
    (tables : Vector NafLookupTable5 n) (i : Fin 256) (t : CompletedPoint) : CompletedPoint :=
  columnPrefixN nafs tables i n (by omega) t

/-- The descending 256-column loop and source completed/projective conversion. -/
def loopN {n : Nat} (nafs : Vector Scalar.Naf5 n) (tables : Vector NafLookupTable5 n) :
    (count : Nat) → count ≤ 256 → ProjectivePoint → ProjectivePoint
  | 0, _, r => r
  | count + 1, bounded, r =>
    let t := columnN nafs tables ⟨count, by omega⟩ r.double
    loopN nafs tables count (by omega) t.as_projective

/-- The concrete serial width-five Straus path for equally sized scalar and point inputs. -/
def vartimeMultiscalarMulN {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector EdwardsPoint n) : EdwardsPoint :=
  let nafs := scalars.map Scalar.non_adjacent_form5
  let tables := points.map NafLookupTable5.ofPoint
  (loopN nafs tables 256 (by decide) ProjectivePoint.identity).as_extended

end Solanalib.Specs.Curve25519Dalek.Straus
