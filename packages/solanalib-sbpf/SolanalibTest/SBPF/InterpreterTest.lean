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
32-bit sign-extending add quirk, and a taken conditional branch.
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

/-! ## Unsigned PQR immediates

The reference VM zero-extends the 32-bit immediate of `udiv64`, `urem64` and
`uhmul64` (`insn.imm as u32 as u64`) and sign-extends it for `lmul64`, `sdiv64`,
`srem64` and `shmul64`. The programs below set `r0 = 2^63` (or `2^62` in the
signed controls) with `mov64 r0, 1; lsh64 r0, k`. -/

/-- `udiv64 r0, 0xffffffff` divides by `2^32 - 1`, not by `2^64 - 1`, so
`2^63 / 0xffffffff` returns `2^31`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0x56, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 2147483648 := by native_decide

/-- `udiv64 r0, 0x80000000` divides by `2^31`, so it returns `2^32`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0x56, 0, 0, 0, 0, 0, 0, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 4294967296 := by native_decide

/-- `urem64 r0, 0xffffffff` reduces modulo `2^32 - 1`: `2^63 = 2^31 (mod 2^32 - 1)`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0x76, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 2147483648 := by native_decide

/-- `urem64 r0, 0x80000000` reduces modulo `2^31`, so it returns `0`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0x76, 0, 0, 0, 0, 0, 0, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0 := by native_decide

/-- `uhmul64 r0, 0xffffffff` returns the high word of `2^63 * (2^32 - 1)`,
which is `2^31 - 1`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0x36, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 2147483647 := by native_decide

/-- `uhmul64 r0, 0x80000000` returns the high word of `2^63 * 2^31`, which
is `2^30`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0x36, 0, 0, 0, 0, 0, 0, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 1073741824 := by native_decide

/-- Control: the register form agrees with the immediate form.
`mov32 r1, -1` sets `r1 = 0xffffffff`, and `udiv64 r0, r1` returns `2^31`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3f, 0, 0, 0,
         0xb4, 0x01, 0, 0, 0xff, 0xff, 0xff, 0xff,
         0x5e, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 2147483648 := by native_decide

/-- Control: `sdiv64` still sign-extends its immediate. From `r0 = 2^62`,
`sdiv64 r0, -3` returns `-(2^62 / 3)`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3e, 0, 0, 0,
         0xd6, 0, 0, 0, 0xfd, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some (-1537228672809129301) := by native_decide

/-- Control: `shmul64` still sign-extends its immediate. From `r0 = 2^62`,
`shmul64 r0, -3` returns the high word of `-3 * 2^62`, which is `-1`. -/
example :
    run [0xb7, 0, 0, 0, 1, 0, 0, 0,
         0x67, 0, 0, 0, 0x3e, 0, 0, 0,
         0xb6, 0, 0, 0, 0xfd, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFFFFFFFFFF := by native_decide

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

end SolanalibTest.SBPF.Interpreter
