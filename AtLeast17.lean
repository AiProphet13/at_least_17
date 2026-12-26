/-
Every program of the 60-bit puzzle has at least 17 instructions.
The imported pieces are made by run_search.py: each one is an answer of the compiled search for
9 helpers, as a theorem of its own.
-/
import S09_levels
import S09_48_00
import S09_48_01
import S09_48_02
import S09_48_03
import S09_48_04
import S09_48_05
import S09_48_06
import S09_48_07
import S09_48_08
import S09_48_09
import S09_48_10
import S09_48_11
import S09_48_12
import S09_48_13
import S09_48_14
import S09_48_15
import S09_48_16
import S09_48_17
import S09_48_18
import S09_48_19
import S09_48_20
import S09_48_21
import S09_48_22
import S09_48_23
import S09_48_24
import S09_48_25
import S09_48_26
import S09_48_27
import S09_48_28
import S09_48_29
import S09_48_30
import S09_48_31
import S09_48_32
import S09_48_33
import S09_48_34
import S09_48_35
import S09_48_36
import S09_48_37
import S09_48_38
import S09_48_39
import S09_48_40
import S09_48_41
import S09_48_42
import S09_48_43
import S09_48_44
import S09_48_45
import S09_48_46
import S09_48_47

namespace Search17
open DoubleLilyPad

theorem all_parts_9 : AllParts 9 48 := by
  intro i hi
  match i, hi with
  | 0, _ => exact S09_48_00
  | 1, _ => exact S09_48_01
  | 2, _ => exact S09_48_02
  | 3, _ => exact S09_48_03
  | 4, _ => exact S09_48_04
  | 5, _ => exact S09_48_05
  | 6, _ => exact S09_48_06
  | 7, _ => exact S09_48_07
  | 8, _ => exact S09_48_08
  | 9, _ => exact S09_48_09
  | 10, _ => exact S09_48_10
  | 11, _ => exact S09_48_11
  | 12, _ => exact S09_48_12
  | 13, _ => exact S09_48_13
  | 14, _ => exact S09_48_14
  | 15, _ => exact S09_48_15
  | 16, _ => exact S09_48_16
  | 17, _ => exact S09_48_17
  | 18, _ => exact S09_48_18
  | 19, _ => exact S09_48_19
  | 20, _ => exact S09_48_20
  | 21, _ => exact S09_48_21
  | 22, _ => exact S09_48_22
  | 23, _ => exact S09_48_23
  | 24, _ => exact S09_48_24
  | 25, _ => exact S09_48_25
  | 26, _ => exact S09_48_26
  | 27, _ => exact S09_48_27
  | 28, _ => exact S09_48_28
  | 29, _ => exact S09_48_29
  | 30, _ => exact S09_48_30
  | 31, _ => exact S09_48_31
  | 32, _ => exact S09_48_32
  | 33, _ => exact S09_48_33
  | 34, _ => exact S09_48_34
  | 35, _ => exact S09_48_35
  | 36, _ => exact S09_48_36
  | 37, _ => exact S09_48_37
  | 38, _ => exact S09_48_38
  | 39, _ => exact S09_48_39
  | 40, _ => exact S09_48_40
  | 41, _ => exact S09_48_41
  | 42, _ => exact S09_48_42
  | 43, _ => exact S09_48_43
  | 44, _ => exact S09_48_44
  | 45, _ => exact S09_48_45
  | 46, _ => exact S09_48_46
  | 47, _ => exact S09_48_47
  | i + 48, hi => exact absurd hi (by omega)

/-- **Every program of the real 6-register puzzle (start values 3 and 5, one number per instruction,
values up to 10^18) that makes all seven targets has at least 17 instructions.** -/
theorem at_least_17 {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : 17 ≤ m :=
  bound_of_runs (nh := 9) (n := 48) (by decide) (by decide) S09_levels all_parts_9 hm hall

#print axioms at_least_17

end Search17
