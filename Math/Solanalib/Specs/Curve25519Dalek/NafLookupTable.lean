module

public import Solanalib.Specs.Curve25519Dalek.CurveModels

@[expose] public section

/-!
# Direct width-five lookup table

The serial Straus path constructs eight cached odd multiples. The recursive fold below
performs the same seven ascending table writes as `NafLookupTable5::from` in `src/window.rs`.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- Source storage for the odd multiples from one through fifteen. -/
abbrev NafLookupTable5 := Vector ProjectiveNielsPoint 8

namespace NafLookupTable5

/-- The first `count` writes of the source table-building loop. -/
def fill (twice : EdwardsPoint) (initial : NafLookupTable5) :
    (count : Nat) → count ≤ 7 → NafLookupTable5
  | 0, _ => initial
  | count + 1, bound =>
    let table := fill twice initial count (by omega)
    table.set (count + 1)
      ((twice.add_niels (table[count]'(by omega))).as_extended.as_projective_niels)
      (by omega)

/-- Source `From<&EdwardsPoint>` for the width-five projective table. -/
def ofPoint (a : EdwardsPoint) : NafLookupTable5 :=
  let initial := Vector.replicate 8 a.as_projective_niels
  let twice := a.double
  fill twice initial 7 (by decide)

/-- Source array selection. The NAF loop establishes an odd digit below sixteen. -/
def select (table : NafLookupTable5) (x : Nat) : ProjectiveNielsPoint :=
  table[x / 2]!

end NafLookupTable5

end Solanalib.Specs.Curve25519Dalek
