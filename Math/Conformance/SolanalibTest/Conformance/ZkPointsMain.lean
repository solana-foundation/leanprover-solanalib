module

public import Solanalib.Specs.Curve25519Dalek.Ristretto

@[expose] public section

/-!
# Ristretto comparison executable

Evaluate the actual concrete Ristretto functions on a shared TSV fixture. Expected values are
checked by the Python comparison driver and are never used to compute these observations.
This executable supplies finite comparison evidence, not a proof about Rust.
-/

namespace SolanalibTest.Conformance.ZkPoints

open Solanalib.Specs.Curve25519Dalek

/-- Decode one hexadecimal digit in a fixture. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Decode complete hexadecimal byte pairs, rejecting an odd final digit. -/
def parseHex : List Char → Option (List UInt8)
  | [] => some []
  | high :: low :: rest => do
    let high ← hexDigit high
    let low ← hexDigit low
    let rest ← parseHex rest
    return UInt8.ofNat (16 * high + low) :: rest
  | [_] => none

/-- Require the fixed width of the selected source array. -/
def parseBytes (n : Nat) (text : String) : Option (Vector UInt8 n) := do
  let bytes ← parseHex text.toList
  if length : bytes.length = n then
    return ⟨⟨bytes⟩, length⟩
  else none

/-- Encode observed bytes without changing their order. -/
def encode (bytes : Vector UInt8 32) : String :=
  let digit := fun n => if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)
  String.ofList (bytes.toList.flatMap fun byte =>
    [digit (byte.toNat / 16), digit (byte.toNat % 16)])

/-- Observe the actual source compression and identity check after successful decoding. -/
def observe (point : Option RistrettoPoint) : String :=
  match point with
  | none => "none"
  | some point => encode point.compress ++ "|" ++ (if point.isIdentity then "1" else "0")

/-- Run direct decoding or the selected three-term multiplication on shared fixture bytes. -/
def evaluate (operation left right : String) : Option String := do
  if operation = "decode" then
    let bytes ← parseBytes 32 left
    return observe (RistrettoPoint.decompress bytes)
  else if operation = "msm" then
    let [s0, s1, s2] := left.splitOn "," | none
    let [p0, p1, p2] := right.splitOn "," | none
    let s0 ← parseBytes 32 s0
    let s1 ← parseBytes 32 s1
    let s2 ← parseBytes 32 s2
    let p0 ← parseBytes 32 p0
    let p1 ← parseBytes 32 p1
    let p2 ← parseBytes 32 p2
    let result := do
      let p0 ← RistrettoPoint.decompress p0
      let p1 ← RistrettoPoint.decompress p1
      let p2 ← RistrettoPoint.decompress p2
      return RistrettoPoint.vartimeMultiscalarMul
        #v[Scalar.from_bytes_mod_order s0, Scalar.from_bytes_mod_order s1,
          Scalar.from_bytes_mod_order s2] #v[p0, p1, p2]
    return observe result
  else none

end SolanalibTest.Conformance.ZkPoints

/-- Emit observations computed independently of the expected column in the fixture. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected one fixture path")
  let contents ← IO.FS.readFile path
  for line in contents.splitOn "\n" do
    if !line.isEmpty then
      let [id, operation, left, right, _expected] := line.splitOn "\t"
        | throw (IO.userError "invalid fixture row")
      let some observed := SolanalibTest.Conformance.ZkPoints.evaluate operation left right
        | throw (IO.userError s!"invalid operation or bytes for {id}")
      IO.println s!"{id}\t{observed}"
  return 0
