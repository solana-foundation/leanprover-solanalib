module

public import Solanalib.Specs.Curve25519Dalek.Scalar

@[expose] public section

/-!
# Direct width-five non-adjacent form

This specializes the source `Scalar::non_adjacent_form` to the width used by serial Straus.
It retains the five-word buffer, cross-word shifts, parity branch, carry and signed-byte
casts. The integer representation of an `i8` explicitly uses its wrapping interpretation.
The loop has fuel 256: each source iteration advances at least one of the 256 positions.
-/

namespace Solanalib.Specs.Curve25519Dalek.Scalar

/-- The returned source array, with each signed byte represented by its integer value. -/
abbrev Naf5 := Vector Int 256

namespace Naf5

/-- Value of the source signed-byte cast or wrapping arithmetic. -/
def signedByte (value : Int) : Int := (value + 128) % 256 - 128

/-- Source four little-endian words followed by its zero sentinel. -/
def words (a : Value) : Vector Nat 5 :=
  #v[Scalar52.load8 a.bytes 0, Scalar52.load8 a.bytes 8,
    Scalar52.load8 a.bytes 16, Scalar52.load8 a.bytes 24, 0]

/-- Source bit buffer at one position, retaining the wrapped left shift across words. -/
def read (words : Vector Nat 5) (pos : Nat) : Nat :=
  let index := pos / 64
  let bit := pos % 64
  let low := words.toArray[index]! >>> bit
  if bit < 59 then low
  else low ||| ((words.toArray[1 + index]! <<< (64 - bit)) % 2^64)

/-- The source loop state. -/
structure State where
  digits : Naf5
  pos : Nat
  carry : Nat

/-- One source loop iteration, on its in-range position. -/
def step (words : Vector Nat 5) (s : State) (inRange : s.pos < 256) : State :=
  let buffer := read words s.pos
  let window : Nat := (s.carry + (buffer &&& 31)) % 2^64
  if window &&& 1 == 0 then
    ⟨s.digits, s.pos + 1, s.carry⟩
  else if window < 16 then
    ⟨s.digits.set s.pos (signedByte (window : Int)) inRange, s.pos + 5, 0⟩
  else
    ⟨s.digits.set s.pos (signedByte (signedByte (window : Int) - signedByte 32)) inRange,
      s.pos + 5, 1⟩

/-- Functional iteration of the source while loop. -/
def loop (words : Vector Nat 5) : Nat → State → Naf5
  | 0, s => s.digits
  | fuel + 1, s =>
    if inRange : s.pos < 256 then loop words fuel (step words s inRange) else s.digits

end Naf5

/-- Source `Scalar::non_adjacent_form(5)`. -/
def non_adjacent_form5 (a : Value) : Naf5 :=
  Naf5.loop (Naf5.words a) 256 ⟨Vector.replicate 256 0, 0, 0⟩

end Solanalib.Specs.Curve25519Dalek.Scalar
