module

public import Lean.Data.Json
public import Solanalib.Specs.SolanaZkSdk.PubkeyValidityDirect
public import Solanalib.Specs.SolanaZkSdk.ZeroCiphertextDirect
public import Solanalib.Specs.SolanaZkSdk.CiphertextCommitmentEquality
public import Solanalib.Specs.SolanaZkSdk.CiphertextCiphertextEquality
public import Solanalib.Specs.SolanaZkSdk.GroupedValidity2
public import Solanalib.Specs.SolanaZkSdk.GroupedValidity3
public import Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2
public import Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3
public import Solanalib.Specs.SolanaZkSdk.PercentageWithCap

@[expose] public section

/-!
# Direct sigma-verifier replay executable

Each JSONL fixture supplies public-point encodings, the source proof serialization, generators
and a tape of native 64-byte challenges. This executable calls the actual direct verifier and
records every transcript append and challenge. The comparison driver checks the result and
replays these events against native Merlin, including the transcript state after early returns.

Proof fields are read in the source `to_bytes` order. The test adapter reports proof-length and
scalar-canonicality failures separately from verifier calls, using the direct scalar decoder.
Parsed scalar responses retain their input bytes without implicit reduction in this runner.
Malformed compressed announcements remain raw until the actual verifier examines them. Tags
and any additional fixture fields are ignored. No expected result is an evaluation input.
-/

namespace SolanalibTest.Conformance.ZkVerifiers

open Lean
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk

/-- Decode one hexadecimal digit in a fixture. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Decode full byte pairs, rejecting incomplete or invalid hexadecimal input. -/
def parseHex : List Char → Option (List UInt8)
  | [] => some []
  | high :: low :: rest => do
    let high ← hexDigit high
    let low ← hexDigit low
    let rest ← parseHex rest
    return UInt8.ofNat (16 * high + low) :: rest
  | [_] => none

/-- Require the complete source array length without padding or truncation. -/
def parseBytes (n : Nat) (text : String) : Except String (Vector UInt8 n) := do
  let some bytes := parseHex text.toList | throw "invalid hexadecimal bytes"
  if length : bytes.length = n then
    return ⟨⟨bytes⟩, length⟩
  else throw s!"expected {n} bytes, received {bytes.length}"

/-- Encode all bytes in their observed order. -/
def encode (bytes : List UInt8) : String :=
  let digit := fun n => if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)
  String.ofList (bytes.flatMap fun byte =>
    [digit (byte.toNat / 16), digit (byte.toNat % 16)])

/-- Decode fixture public points and generators with the concrete Dalek decoder. -/
def parsePoint (text : String) : Except String RistrettoPoint := do
  let bytes ← parseBytes 32 text
  let some point := RistrettoPoint.decompress bytes
    | throw "fixture public point or generator does not decompress"
  return point

/-- Split a fixed-size proof into its consecutive source 32-byte fields. -/
def proofChunks (count : Nat) (text : String) :
    Except String (Vector (Vector UInt8 32) count) := do
  let bytes ← parseBytes (count * 32) text
  return Vector.ofFn fun i => Vector.ofFn fun j =>
    bytes[i.val * 32 + j.val]'(by omega)

/-- One observable call to the source transcript interface. -/
structure Event where
  kind : String
  label : List UInt8
  data : List UInt8

/-- The replay provider state, including underflow evidence that cannot be discarded. -/
structure ReplayState where
  tape : Array (Vector UInt8 64)
  events : Array Event := #[]
  nextChallenge : Nat := 0
  exhausted : Bool := false

/-- Replay native challenge bytes and record the exact source transcript call sequence. -/
def transcript : SigmaTranscript where
  State := ReplayState
  appendMessage := fun state label data =>
    { state with events := state.events.push ⟨"append", label, data⟩ }
  challengeBytes := fun state label =>
    let available := state.tape[state.nextChallenge]?
    let bytes := available.getD (Vector.replicate 64 0)
    (bytes, { state with
      events := state.events.push ⟨"challenge", label, bytes.toList⟩
      nextChallenge := state.nextChallenge + 1
      exhausted := state.exhausted || available.isNone })

/-- The fixed input schema after fixture validation and direct public-point decoding. -/
structure Fixture where
  id : String
  family : String
  publics : List RistrettoPoint
  proof : String
  cap : UInt64
  generators : SigmaGenerators
  challenges : Array (Vector UInt8 64)

/-- Read a decimal source `u64`, defaulting only when the optional field is absent. -/
def parseCap (value : Json) : Except String UInt64 := do
  let text ← match value.getObjVal? "cap" with
    | .ok field => field.getStr?
    | .error _ => pure "0"
  let some cap := text.toNat? | throw "cap must be an unsigned decimal string"
  if cap < 2^64 then return UInt64.ofNat cap
  else throw "cap is outside the source u64 range"

/-- Read only evaluation inputs; tags and other fields never affect observations. -/
def parseFixture (value : Json) : Except String Fixture := do
  let id ← (← value.getObjVal? "id").getStr?
  let family ← (← value.getObjVal? "family").getStr?
  let publics ← (← (← value.getObjVal? "publics").getArr?).toList.mapM fun point => do
    parsePoint (← point.getStr?)
  let proof ← (← value.getObjVal? "proof").getStr?
  let cap ← parseCap value
  let G ← parsePoint (← (← value.getObjVal? "g").getStr?)
  let H ← parsePoint (← (← value.getObjVal? "h").getStr?)
  let challenges ← (← (← value.getObjVal? "challenges").getArr?).mapM fun bytes => do
    parseBytes 64 (← bytes.getStr?)
  return ⟨id, family, publics, proof, cap, ⟨G, H⟩, challenges⟩

/-- Normalize the explicit source error constructors without losing their distinctions. -/
def errorName : SigmaProofVerificationError → String
  | .AlgebraicRelation => "algebraic"
  | .Deserialization => "deserialization"
  | .MultiscalarMul => "multiscalar"
  | .Transcript _ => "transcript"
  | .IdentityPoint => "identity"

/-- Observe a verifier return and retain its exact final transcript-provider state. -/
def observe {Error : Type} (cause : Error → SigmaProofVerificationError)
    (run : Except Error Unit × ReplayState) : String × ReplayState :=
  (match run.1 with
    | .ok () => "ok"
    | .error error => errorName (cause error), run.2)

/-- Call the public-key verifier on the source two-field proof serialization. -/
def runPubkey (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P] := fixture.publics | throw "pubkey requires one public point"
  let p ← proofChunks 2 fixture.proof
  let proof : PubkeyValidityProof := ⟨p[0], ⟨p[1]⟩⟩
  return observe PubkeyValidityProofVerificationError.cause
    (proof.verifyDirect transcript fixture.generators.H P state)

/-- Call the zero-ciphertext verifier, preserving its unvalidated second announcement. -/
def runZero (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P, C, D] := fixture.publics | throw "zero requires three public points"
  let p ← proofChunks 3 fixture.proof
  let proof : ZeroCiphertextProof := ⟨p[0], p[1], ⟨p[2]⟩⟩
  return observe ZeroCiphertextProofVerificationError.cause
    (proof.verifyDirect transcript fixture.generators.H P C D state)

/-- Call the ciphertext-to-commitment equality verifier with source public-field order. -/
def runCommitmentEquality (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P, Cct, D, Ccomm] := fixture.publics
    | throw "ct-commitment requires four public points"
  let p ← proofChunks 6 fixture.proof
  let proof : CiphertextCommitmentEqualityProof :=
    ⟨p[0], p[1], p[2], ⟨p[3]⟩, ⟨p[4]⟩, ⟨p[5]⟩⟩
  return observe EqualityProofVerificationError.cause
    (proof.verifyDirect transcript fixture.generators ⟨P, Cct, D, Ccomm⟩ state)

/-- Call the ciphertext-to-ciphertext verifier without adding guards on its second ciphertext. -/
def runCiphertextEquality (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [Pf, Ps, Cf, Df, Cs, Ds] := fixture.publics
    | throw "ct-ciphertext requires six public points"
  let p ← proofChunks 7 fixture.proof
  let proof : CiphertextCiphertextEqualityProof :=
    ⟨p[0], p[1], p[2], p[3], ⟨p[4]⟩, ⟨p[5]⟩, ⟨p[6]⟩⟩
  return observe EqualityProofVerificationError.cause
    (proof.verifyDirect transcript fixture.generators ⟨Pf, Ps, Cf, Df, Cs, Ds⟩ state)

/-- Read the source two-handle proof, shared unchanged by the batched wrapper. -/
def grouped2Proof (text : String) : Except String GroupedValidity2.Proof := do
  let p ← proofChunks 5 text
  return ⟨p[0], p[1], p[2], ⟨p[3]⟩, ⟨p[4]⟩⟩

/-- Read the source three-handle proof, shared unchanged by the batched wrapper. -/
def grouped3Proof (text : String) : Except String GroupedValidity3.Proof := do
  let p ← proofChunks 6 text
  return ⟨p[0], p[1], p[2], p[3], ⟨p[4]⟩, ⟨p[5]⟩⟩

/-- Call the public two-handle verifier, including context hashing and public guards. -/
def runGrouped2 (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P0, P1, C, D0, D1] := fixture.publics
    | throw "grouped2 requires five public points"
  let proof ← grouped2Proof fixture.proof
  return observe ValidityProofVerificationError.cause
    (GroupedValidity2.verify transcript fixture.generators proof ⟨P0, P1, C, D0, D1⟩ state)

/-- Call the public three-handle verifier, including its optional auditor-key behavior. -/
def runGrouped3 (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P0, P1, P2, C, D0, D1, D2] := fixture.publics
    | throw "grouped3 requires seven public points"
  let proof ← grouped3Proof fixture.proof
  return observe ValidityProofVerificationError.cause
    (GroupedValidity3.verify transcript fixture.generators proof
      ⟨P0, P1, P2, C, D0, D1, D2⟩ state)

/-- Call the batched two-handle wrapper with each low/high field in its source position. -/
def runBatched2 (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P0, P1, Clo, Chi, D0lo, D0hi, D1lo, D1hi] := fixture.publics
    | throw "batched2 requires eight public points"
  let proof ← grouped2Proof fixture.proof
  return observe ValidityProofVerificationError.cause
    (BatchedGroupedValidity2.verify transcript fixture.generators ⟨proof⟩
      ⟨P0, P1, Clo, Chi, D0lo, D0hi, D1lo, D1hi⟩ state)

/-- Call the batched three-handle wrapper without prechecking its combined commitment. -/
def runBatched3 (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [P0, P1, P2, Clo, Chi, D0lo, D0hi, D1lo, D1hi, D2lo, D2hi] := fixture.publics
    | throw "batched3 requires eleven public points"
  let proof ← grouped3Proof fixture.proof
  return observe ValidityProofVerificationError.cause
    (BatchedGroupedValidity3.verify transcript fixture.generators ⟨proof⟩
      ⟨P0, P1, P2, Clo, Chi, D0lo, D0hi, D1lo, D1hi, D2lo, D2hi⟩ state)

/-- Call the percentage verifier with the max subproof before the equality subproof. -/
def runPercentage (fixture : Fixture) (state : ReplayState) :
    Except String (String × ReplayState) := do
  let [Cmax, Cdelta, Cclaimed] := fixture.publics
    | throw "percentage requires three public points"
  let p ← proofChunks 8 fixture.proof
  let proof : PercentageWithCapProof :=
    ⟨⟨p[0], ⟨p[1]⟩, ⟨p[2]⟩⟩, ⟨p[3], p[4], ⟨p[5]⟩, ⟨p[6]⟩, ⟨p[7]⟩⟩⟩
  return observe PercentageWithCapProofVerificationError.cause
    (proof.verifyDirect transcript fixture.generators Cmax Cdelta Cclaimed fixture.cap state)

/-- Evaluate one family with an empty observable event sequence. -/
def runFixture (fixture : Fixture) : Except String (String × ReplayState) :=
  let state : ReplayState := { tape := fixture.challenges }
  match fixture.family with
  | "pubkey" => runPubkey fixture state
  | "zero" => runZero fixture state
  | "ct-commitment" => runCommitmentEquality fixture state
  | "ct-ciphertext" => runCiphertextEquality fixture state
  | "grouped2" => runGrouped2 fixture state
  | "grouped3" => runGrouped3 fixture state
  | "batched2" => runBatched2 fixture state
  | "batched3" => runBatched3 fixture state
  | "percentage" => runPercentage fixture state
  | _ => .error s!"unknown verifier family {fixture.family}"

/-- Source proof widths and canonical scalar slots, for the separately reported parser adapter. -/
def proofShape (family : String) : Except String (Nat × List Nat) :=
  match family with
  | "pubkey" => .ok (2, [1])
  | "zero" => .ok (3, [2])
  | "ct-commitment" => .ok (6, [3, 4, 5])
  | "ct-ciphertext" => .ok (7, [4, 5, 6])
  | "grouped2" | "batched2" => .ok (5, [3, 4])
  | "grouped3" | "batched3" => .ok (6, [4, 5])
  | "percentage" => .ok (8, [1, 2, 5, 6, 7])
  | _ => .error s!"unknown verifier family {family}"

/-- Test-only parser boundary: fixed width and the existing source canonical-scalar decoder.
Compressed point fields remain uninterpreted, exactly as in the SDK proof byte parsers. -/
def proofParses (family proof : String) : Except String Bool := do
  let (count, scalarSlots) ← proofShape family
  match proofChunks count proof with
  | .error _ => return false
  | .ok fields =>
    return scalarSlots.all fun index =>
      ((fields[index]?).bind Scalar.from_canonical_bytes).isSome

/-- Serialize the raw transcript bytes without interpreting labels as text. -/
def eventJson (event : Event) : Json := Json.mkObj [
  ("kind", toJson event.kind),
  ("label", toJson (encode event.label)),
  ("data", toJson (encode event.data))]

/-- Emit verifier observations and the challenge-tape integrity counters. -/
def evaluate (value : Json) : Except String Json := do
  let id ← (← value.getObjVal? "id").getStr?
  let family ← (← value.getObjVal? "family").getStr?
  let proof ← (← value.getObjVal? "proof").getStr?
  let parses ← proofParses family proof
  let (result, state) ← if parses then do
      let fixture ← parseFixture value
      runFixture fixture
    else do
      let tape ← (← (← value.getObjVal? "challenges").getArr?).mapM fun bytes => do
        parseBytes 64 (← bytes.getStr?)
      pure ("deserialization", { tape := tape : ReplayState })
  return Json.mkObj [
    ("id", toJson id),
    ("stage", toJson (if parses then "verify" else "parser")),
    ("result", toJson result),
    ("events", Json.arr (state.events.map eventJson)),
    ("tape_exhausted", toJson state.exhausted),
    ("challenges_used", toJson state.nextChallenge)]

end SolanalibTest.Conformance.ZkVerifiers

/-- Replay every nonempty fixture line, failing on malformed fixtures rather than guessing. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected one JSONL fixture path")
  let contents ← IO.FS.readFile path
  for line in contents.splitOn "\n" do
    if !line.trimAscii.toString.isEmpty then
      let value ← match Lean.Json.parse line with
        | .ok value => pure value
        | .error error => throw (IO.userError s!"invalid fixture JSON: {error}")
      match SolanalibTest.Conformance.ZkVerifiers.evaluate value with
      | .ok observed => IO.println observed.compress
      | .error error => throw (IO.userError s!"invalid verifier fixture: {error}")
  return 0
