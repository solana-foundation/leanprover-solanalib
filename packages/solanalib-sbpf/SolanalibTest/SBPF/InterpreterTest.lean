/-
Copyright (c) 2026 Solana Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Solanalib Contributors
-/
import Solanalib.SBPF.Interpreter

/-!
# Regression tests for `Solanalib.SBPF.Interpreter`

End-to-end execution of small hand-assembled sBPF programs through `bpfInterp`,
pinning the final `BPF_Success` return value. Exercises 64-bit move/add, the
32-bit sign-extending add quirk, a taken conditional branch, and internal
calls (many in sequence, nested, and unbounded recursion).
-/

namespace SolanalibTest.SBPF.Interpreter

open Solanalib.SBPF

/-- Run a byte program from the initial state and project the success value. -/
def run (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v2) true 0x100000000 with
  | .success v => some v
  | _ => none

/-! ## Basic arithmetic -/

/-- `mov64 r0, 5; exit` returns `5`. -/
example : run [0xb7, 0x00, 0, 0, 5, 0, 0, 0,
               0x95, 0, 0, 0, 0, 0, 0, 0] = some 5 := by native_decide

/-- `mov64 r0, 5; add64 r0, 3; exit` returns `8`. -/
example :
    run [0xb7, 0x00, 0, 0, 5, 0, 0, 0,
         0x07, 0x00, 0, 0, 3, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 8 := by native_decide

/-- `mov64 r0, 7; mov64 r1, 2; sub64 r0, r1; exit` returns `5` (register
subtraction is `dst - src` in both versions). -/
example :
    run [0xb7, 0x00, 0, 0, 7, 0, 0, 0,
         0xb7, 0x01, 0, 0, 2, 0, 0, 0,
         0x1f, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 5 := by native_decide

/-- sBPF `v2` quirk: `sub` with an *immediate* computes `imm - dst`, not
`dst - imm`. `mov64 r0, 10; sub64 r0, 3; exit` yields `3 - 10` (wrapped), not
`7`. -/
example :
    run [0xb7, 0x00, 0, 0, 10, 0, 0, 0,
         0x17, 0x00, 0, 0, 3, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some ((3 : U64) - 10) := by native_decide

/-! ## Control flow -/

/-- `mov64 r0,1; mov64 r1,1; jeq r0,r1,+1; mov64 r0,99; exit` takes the branch,
skipping the `mov r0, 99`, so it returns `1`. -/
example :
    run [0xb7, 0x00, 0, 0, 1, 0, 0, 0,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x1d, 0x10, 1, 0, 0, 0, 0, 0,
         0xb7, 0x00, 0, 0, 99, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 1 := by native_decide

/-- The same program with `r1 = 2` does not branch, so it returns `99`. -/
example :
    run [0xb7, 0x00, 0, 0, 1, 0, 0, 0,
         0xb7, 0x01, 0, 0, 2, 0, 0, 0,
         0x1d, 0x10, 1, 0, 0, 0, 0, 0,
         0xb7, 0x00, 0, 0, 99, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 99 := by native_decide

/-! ## 32-bit sign extension

`add32 r0, 0x80000000` lands a value with bit 31 set, which is sign-extended
into the upper word — so `r0 = 0xFFFFFFFF80000000`. -/
example :
    run [0xb7, 0x00, 0, 0, 0, 0, 0, 0,
         0x04, 0x00, 0, 0, 0x00, 0x00, 0x00, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFF80000000 := by native_decide

/-! ## Calls

The call stack is bounded by nesting depth, not by how many calls a program
makes. -/

/-- `run` with a caller-chosen step budget. -/
def runFuel (fuel : Nat) (prog : BpfBin) : Option U64 :=
  match bpfInterp fuel prog (initBpfState initRegMap initMem (BitVec.ofNat 64 fuel) .v2)
      true 0x100000000 with
  | .success v => some v
  | _ => none

/-- `mov64 r6, 0; call 5; add64 r6, 1; jne r6, n, -3; exit; mov64 r0, 7; exit`:
calls the function at pc 5 `n` times, one after another, then returns `7`. -/
def seqCalls (n : U8) : BpfBin :=
  [0xb7, 0x06, 0, 0, 0, 0, 0, 0,
   0x85, 0x10, 0, 0, 5, 0, 0, 0,
   0x07, 0x06, 0, 0, 1, 0, 0, 0,
   0x55, 0x06, 0xfd, 0xff, n, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0,
   0xb7, 0x00, 0, 0, 7, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

/-- Ten sequential calls return `7`. -/
example : runFuel 1000 (seqCalls 10) = some 7 := by native_decide

/-- More sequential calls than `maxCallDepth` still return `7`: each call
returns before the next, so the depth never exceeds one. -/
example : runFuel 1000 (seqCalls 70) = some 7 := by native_decide
example : runFuel 2000 (seqCalls 200) = some 7 := by native_decide

/-- Nested calls restore the caller's `r6`: main sets `r6 = 5` and calls a
function that sets `r6 = 9` and calls another that sets `r6 = 1`; back in main
`mov64 r0, r6` yields `5`. -/
example :
    runFuel 64
      [0xb7, 0x06, 0, 0, 5, 0, 0, 0,
       0x85, 0x10, 0, 0, 4, 0, 0, 0,
       0xbf, 0x60, 0, 0, 0, 0, 0, 0,
       0x95, 0, 0, 0, 0, 0, 0, 0,
       0xb7, 0x06, 0, 0, 9, 0, 0, 0,
       0x85, 0x10, 0, 0, 8, 0, 0, 0,
       0x95, 0, 0, 0, 0, 0, 0, 0,
       0x95, 0, 0, 0, 0, 0, 0, 0,
       0xb7, 0x06, 0, 0, 1, 0, 0, 0,
       0x95, 0, 0, 0, 0, 0, 0, 0] = some 5 := by native_decide

/-- Unbounded recursion (`call 0` at pc 0) is still stopped by the depth limit. -/
example :
    runFuel 1000
      [0x85, 0x10, 0, 0, 0, 0, 0, 0,
       0x95, 0, 0, 0, 0, 0, 0, 0] = none := by native_decide

end SolanalibTest.SBPF.Interpreter
