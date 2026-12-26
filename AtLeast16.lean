/-
Every program of the 60-bit puzzle has at least 16 instructions.
The imported pieces are made by run_search.py: each one is an answer of the compiled search for
8 helpers, as a theorem of its own.
-/
import S08_levels
import S08_32_00
import S08_32_01
import S08_32_02
import S08_32_03
import S08_32_04
import S08_32_05
import S08_32_06
import S08_32_07
import S08_32_08
import S08_32_09
import S08_32_10
import S08_32_11
import S08_32_12
import S08_32_13
import S08_32_14
import S08_32_15
import S08_32_16
import S08_32_17
import S08_32_18
import S08_32_19
import S08_32_20
import S08_32_21
import S08_32_22
import S08_32_23
import S08_32_24
import S08_32_25
import S08_32_26
import S08_32_27
import S08_32_28
import S08_32_29
import S08_32_30
import S08_32_31

namespace Search17
open DoubleLilyPad

theorem all_parts_8 : AllParts 8 32 := by
  intro i hi
  match i, hi with
  | 0, _ => exact S08_32_00
  | 1, _ => exact S08_32_01
  | 2, _ => exact S08_32_02
  | 3, _ => exact S08_32_03
  | 4, _ => exact S08_32_04
  | 5, _ => exact S08_32_05
  | 6, _ => exact S08_32_06
  | 7, _ => exact S08_32_07
  | 8, _ => exact S08_32_08
  | 9, _ => exact S08_32_09
  | 10, _ => exact S08_32_10
  | 11, _ => exact S08_32_11
  | 12, _ => exact S08_32_12
  | 13, _ => exact S08_32_13
  | 14, _ => exact S08_32_14
  | 15, _ => exact S08_32_15
  | 16, _ => exact S08_32_16
  | 17, _ => exact S08_32_17
  | 18, _ => exact S08_32_18
  | 19, _ => exact S08_32_19
  | 20, _ => exact S08_32_20
  | 21, _ => exact S08_32_21
  | 22, _ => exact S08_32_22
  | 23, _ => exact S08_32_23
  | 24, _ => exact S08_32_24
  | 25, _ => exact S08_32_25
  | 26, _ => exact S08_32_26
  | 27, _ => exact S08_32_27
  | 28, _ => exact S08_32_28
  | 29, _ => exact S08_32_29
  | 30, _ => exact S08_32_30
  | 31, _ => exact S08_32_31
  | i + 32, hi => exact absurd hi (by omega)

/-- **Every program of the real 6-register puzzle (start values 3 and 5, one number per instruction,
values up to 10^18) that makes all seven targets has at least 16 instructions.** -/
theorem at_least_16 {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : 16 ≤ m :=
  bound_of_runs (nh := 8) (n := 32) (by decide) (by decide) S08_levels all_parts_8 hm hall

#print axioms at_least_16

end Search17
