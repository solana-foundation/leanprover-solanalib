module

public import Solanalib.Specs.Curve25519Dalek.RistrettoMsm
public import Solanalib.Specs.Curve25519Dalek.RistrettoOperations

@[expose] public section

/-!
# Extended Ristretto operation comparison

Replay shared fixtures through the concrete variable-time Straus, constant-time Straus,
variable-base multiplication, addition and subtraction implementations. Public point recipes
retain intermediate representations, including long operation sequences. Raw test recipes
inject independently validated extended coordinates with every limb below `2^53`; they are
compared with a separate safe binding of the unchanged original Dalek modules.
The expected-value column is ignored. This is finite returned-value evidence, not a Rust proof.
-/

namespace SolanalibTest.Conformance.ZkExtendedPoints

open Solanalib.Specs.Curve25519Dalek

/-- One hexadecimal digit in a shared fixture. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Decode byte pairs without accepting an unmatched final digit. -/
def parseHex : List Char → Option (List UInt8)
  | [] => some []
  | high :: low :: rest => do
    let high ← hexDigit high
    let low ← hexDigit low
    let rest ← parseHex rest
    return UInt8.ofNat (16 * high + low) :: rest
  | [_] => none

/-- Require the exact width of a source scalar or compressed point. -/
def parseBytes (text : String) : Option (Vector UInt8 32) := do
  let bytes ← parseHex text.toList
  if length : bytes.length = 32 then return ⟨⟨bytes⟩, length⟩ else none

/-- Use the source constructor named by the fixture. -/
def parseScalar (mode encoded : String) : Option Scalar.Value := do
  let bytes ← parseBytes encoded
  if mode = "canonical" then Scalar.from_canonical_bytes bytes
  else if mode = "reduce" then some (Scalar.from_bytes_mod_order bytes)
  else none

/-- Decode a valid source point; malformed fixture encodings stop replay. -/
def decodedPoint (encoded : String) : Option RistrettoPoint := do
  RistrettoPoint.decompress (← parseBytes encoded)

/-- Test-only constructor for the twenty explicitly bounded source coordinate limbs. -/
def rawPoint (encoded : String) : Option RistrettoPoint := do
  let limbs ← (encoded.splitOn ".").mapM String.toNat?
  if !limbs.all (fun limb => decide (limb < 2^53)) then none else
    match limbs with
    | [x0, x1, x2, x3, x4, y0, y1, y2, y3, y4,
        z0, z1, z2, z3, z4, t0, t1, t2, t3, t4] =>
      return ⟨⟨FieldElement51.ofLimbs x0 x1 x2 x3 x4,
        FieldElement51.ofLimbs y0 y1 y2 y3 y4,
        FieldElement51.ofLimbs z0 z1 z2 z3 z4,
        FieldElement51.ofLimbs t0 t1 t2 t3 t4⟩⟩
    | _ => none

/-- Evaluate a sequence step without compressing and decoding its accumulator. -/
def sequenceStep (point : RistrettoPoint) (operation : String) : Option RistrettoPoint := do
  match operation.splitOn ":" with
  | ["a", encoded] => return point.add (← decodedPoint encoded)
  | ["s", encoded] => return point.sub (← decodedPoint encoded)
  | ["m", encoded] => return RistrettoPoint.scalarMul (← parseScalar "canonical" encoded) point
  | ["r", encoded] => return RistrettoPoint.scalarMul (← parseScalar "reduce" encoded) point
  | _ => none

/-- Retain public intermediate coordinates or independently validated raw test coordinates. -/
def pointOfRecipe (recipe : String) : Option RistrettoPoint := do
  match recipe.splitOn "/" with
  | ["d", encoded] => decodedPoint encoded
  | ["a", left, right] => return (← decodedPoint left).add (← decodedPoint right)
  | ["s", left, right] => return (← decodedPoint left).sub (← decodedPoint right)
  | ["m", encoded, weight] =>
    return RistrettoPoint.scalarMul (← parseScalar "canonical" weight) (← decodedPoint encoded)
  | ["t", encoded] =>
    let point ← decodedPoint encoded
    return (RistrettoPoint.scalarMul (Scalar.neg Scalar.ONE) point).add point
  | ["r", limbs] => rawPoint limbs
  | kind :: start :: operations =>
    if kind = "q" then operations.foldlM sequenceStep (← decodedPoint start)
    else if kind = "qr" then operations.foldlM sequenceStep (← rawPoint start)
    else none
  | _ => none

/-- Cache actual point values so long sequence recipes are evaluated once per run. -/
abbrev PointCache := Std.HashMap String RistrettoPoint

/-- Parse an equally typed list, with a distinct empty-list token. -/
def parseList {α : Type} (parse : String → Option α) (text : String) : Option (List α) :=
  if text = "-" then some [] else (text.splitOn ",").mapM parse

/-- Replay the chosen source multiscalar algorithm on equal-length vectors. -/
def replayMsm (cache : PointCache) (variableTime : Bool) (mode left right : String) :
    Option RistrettoPoint := do
  let scalars ← parseList (parseScalar mode) left
  let points ← parseList (fun recipe => cache[recipe]?) right
  if length : points.length = scalars.length then
    let scalarVector : Vector Scalar.Value scalars.length := ⟨scalars.toArray, by simp⟩
    let pointVector : Vector RistrettoPoint scalars.length :=
      ⟨points.toArray, by simpa using length⟩
    if variableTime then return RistrettoPoint.vartimeMultiscalarMulN scalarVector pointVector
    else return RistrettoPoint.multiscalarMulN scalarVector pointVector
  else none

/-- Evaluate the requested concrete operation without consulting expected results. -/
def evaluate (cache : PointCache) (operation left right : String) : Option RistrettoPoint := do
  match operation.splitOn "-" with
  | ["observe"] => cache[left]?
  | ["add"] => return (← cache[left]?).add (← cache[right]?)
  | ["sub"] => return (← cache[left]?).sub (← cache[right]?)
  | ["mul", mode] =>
    return RistrettoPoint.scalarMul (← parseScalar mode left) (← cache[right]?)
  | ["vt", mode] => replayMsm cache true mode left right
  | ["straus", mode] => replayMsm cache true mode left right
  | ["ct", mode] => replayMsm cache false mode left right
  | _ => none

/-- Extract point recipes from fixture inputs alone, without consulting expected output. -/
def inputRecipes (operation left right : String) : List String :=
  if operation = "observe" then [left]
  else if operation = "add" ∨ operation = "sub" then [left, right]
  else if operation.startsWith "mul-" then [right]
  else if right = "-" then [] else right.splitOn ","

/-- Observe compressed bytes, identity, and all twenty literal output-coordinate limbs. -/
def observe (point : RistrettoPoint) : String :=
  let digit := fun n => if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)
  let encoded := String.ofList (point.compress.toList.flatMap fun byte =>
    [digit (byte.toNat / 16), digit (byte.toNat % 16)])
  let coordinates := [point.point.X, point.point.Y, point.point.Z, point.point.T]
  let limbs := coordinates.flatMap (fun coordinate => coordinate.limbs.toList.map toString)
  encoded ++ "|" ++ (if point.isIdentity then "1" else "0") ++ "|" ++ String.intercalate "." limbs

end SolanalibTest.Conformance.ZkExtendedPoints

/-- Emit one independent observation for every fixture row. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected one fixture path")
  let contents ← IO.FS.readFile path
  let lines := (contents.splitOn "\n").filter (fun line => !line.isEmpty)
  let mut cache : SolanalibTest.Conformance.ZkExtendedPoints.PointCache := {}
  for line in lines do
    let [id, operation, left, right, _expected] := line.splitOn "\t"
      | throw (IO.userError "invalid fixture row")
    for recipe in SolanalibTest.Conformance.ZkExtendedPoints.inputRecipes operation left right do
      if !cache.contains recipe then
        let some value := SolanalibTest.Conformance.ZkExtendedPoints.pointOfRecipe recipe
          | throw (IO.userError s!"invalid point recipe for {id}")
        cache := cache.insert recipe value
  for line in lines do
      let [id, operation, left, right, _expected] := line.splitOn "\t"
        | throw (IO.userError "invalid fixture row")
      let some point :=
          SolanalibTest.Conformance.ZkExtendedPoints.evaluate cache operation left right
        | throw (IO.userError s!"invalid operation, scalar or point recipe for {id}")
      let observed := SolanalibTest.Conformance.ZkExtendedPoints.observe point
      IO.println s!"{id}\t{observed}"
  return 0
