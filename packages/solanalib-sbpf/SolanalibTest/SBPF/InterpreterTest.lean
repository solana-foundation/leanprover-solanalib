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
32-bit sign-extending add quirk, a taken conditional branch, and the
`DivideOverflow` fault of signed division and remainder.
-/

namespace SolanalibTest.SBPF.Interpreter

open Solanalib.SBPF

/-- Run a byte program from the initial state and project the success value. -/
def run (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v2) true 0x100000000 with
  | .success v => some v
  | _ => none

/-- Run a byte program from the initial state and report whether it stops on a
runtime fault (`eflag`), as opposed to success or a malformed instruction. -/
def runsToFault (prog : BpfBin) : Bool :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v2) true 0x100000000 with
  | .eflag => true
  | _ => false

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

/-! ## Signed division overflow

The reference VM raises `DivideOverflow` when the dividend is the minimum
signed value and the divisor is `-1`, for `sdiv` and `srem`, at both widths,
with an immediate or a register divisor. -/

/-- `mov64 r0, 1; lsh64 r0, 63; mov64 r1, -1; sdiv64 r0, r1; exit`
faults: `i64::MIN / -1`
raises `DivideOverflow` (the reproducer of issue #4). -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x3f, 0, 0, 0,
                 0xb7, 1, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0xde, 0x10, 0, 0, 0, 0, 0, 0,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 63; sdiv64 r0, -1; exit`
faults: `i64::MIN / -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x3f, 0, 0, 0,
                 0xd6, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 31; mov64 r1, -1; sdiv32 r0, r1; exit`
faults: `i32::MIN / -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x1f, 0, 0, 0,
                 0xb7, 1, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0xce, 0x10, 0, 0, 0, 0, 0, 0,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 31; sdiv32 r0, -1; exit`
faults: `i32::MIN / -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x1f, 0, 0, 0,
                 0xc6, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 63; mov64 r1, -1; srem64 r0, r1; exit`
faults: `i64::MIN % -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x3f, 0, 0, 0,
                 0xb7, 1, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0xfe, 0x10, 0, 0, 0, 0, 0, 0,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 63; srem64 r0, -1; exit`
faults: `i64::MIN % -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x3f, 0, 0, 0,
                 0xf6, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 31; mov64 r1, -1; srem32 r0, r1; exit`
faults: `i32::MIN % -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x1f, 0, 0, 0,
                 0xb7, 1, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0xee, 0x10, 0, 0, 0, 0, 0, 0,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 31; srem32 r0, -1; exit`
faults: `i32::MIN % -1`
raises `DivideOverflow`. -/
example :
    runsToFault [0xb7, 0, 0, 0, 1, 0, 0, 0,
                 0x67, 0, 0, 0, 0x1f, 0, 0, 0,
                 0xe6, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
                 0x95, 0, 0, 0, 0, 0, 0, 0] = true := by native_decide

/-- `mov64 r0, 1; lsh64 r0, 63; mov64 r1, 1; sdiv64 r0, r1; exit`
returns `i64::MIN`: a divisor other than `-1` does not fault. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0xb7, 1, 0, 0, 1, 0, 0, 0,
         0xde, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x8000000000000000 := by
  native_decide

/-- `mov64 r0, 1; lsh64 r0, 30; sdiv32 r0, -1; exit`
returns `-2^30` as a `u32`, zero-extended: a dividend other than `i32::MIN` does not fault. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x1e, 0, 0, 0,
         0xc6, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xC0000000 := by native_decide

end SolanalibTest.SBPF.Interpreter
