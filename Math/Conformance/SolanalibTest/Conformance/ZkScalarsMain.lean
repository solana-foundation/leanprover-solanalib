module

public import Solanalib.Specs.Curve25519Dalek.ScalarConstructors

@[expose] public section

/-!
# Scalar comparison executable

Evaluate the actual concrete scalar functions on a shared TSV fixture. Expected values are
checked by the Python comparison driver and are never used to compute these observations.
This executable supplies finite comparison evidence, not a proof about Rust.
-/

namespace SolanalibTest.Conformance.ZkScalars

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

/-- Arithmetic on successfully parsed canonical inputs, without an added reducing constructor. -/
def canonicalArithmetic (operation : String) (left right : Vector UInt8 32) : Option String := do
  let some a := Scalar.from_canonical_bytes left | return "none"
  if operation = "canonical-neg" then
    return encode (Scalar.neg a).bytes
  else
    let some b := Scalar.from_canonical_bytes right | return "none"
    let result ← match operation with
      | "canonical-add" => some (Scalar.add a b)
      | "canonical-sub" => some (Scalar.sub a b)
      | "canonical-mul" => some (Scalar.mul a b)
      | _ => none
    return encode result.bytes

/-- Run the selected scalar operation on its actual input bytes. -/
def evaluate (operation left right : String) : Option String := do
  if operation = "wide" then
    let input ← parseBytes 64 left
    return encode (Scalar.from_bytes_mod_order_wide input).bytes
  else if operation = "u64" then
    let input ← parseBytes 8 left
    let value := input.toList.foldr (fun byte rest => byte.toNat + 256 * rest) 0
    return encode (Scalar.from_u64 (UInt64.ofNat value)).bytes
  else
    let left ← parseBytes 32 left
    if operation = "canonical" then
      return match Scalar.from_canonical_bytes left with
        | some value => encode value.bytes
        | none => "none"
    else
      let right ← parseBytes 32 right
      if operation.startsWith "canonical-" then
        canonicalArithmetic operation left right
      else
        let a := Scalar.from_bytes_mod_order left
        let b := Scalar.from_bytes_mod_order right
        let result ← match operation with
          | "reduce" => some a
          | "add" => some (Scalar.add a b)
          | "sub" => some (Scalar.sub a b)
          | "mul" => some (Scalar.mul a b)
          | "neg" => some (Scalar.neg a)
          | _ => none
        return encode result.bytes

end SolanalibTest.Conformance.ZkScalars

/-- Evaluate all nonempty fixture lines and emit only case identities and observed values. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected one fixture path")
  let contents ← IO.FS.readFile path
  for line in contents.splitOn "\n" do
    if !line.isEmpty then
      let [id, operation, left, right, _expected] := line.splitOn "\t"
        | throw (IO.userError "invalid fixture row")
      let some observed := SolanalibTest.Conformance.ZkScalars.evaluate operation left right
        | throw (IO.userError s!"invalid operation or bytes for {id}")
      IO.println s!"{id}\t{observed}"
  return 0
