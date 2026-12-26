/-
From the answers of the search to the theorem about the puzzle.

`levels nh` : no set on the stored levels holds all targets.
`run nh n i` : part `i` (of `n`) of the last level says "no".

Both are plain programs.  When they answer `true` for `nh` helpers and all `n` parts, every program
of the real 6-register puzzle that makes all seven targets has at least `nh + 8` instructions.
-/
import Proof

namespace Search17
open DoubleLilyPad

/-- No set on the levels `0 .. nh - 4` holds all targets. -/
def levels (nh : Nat) : Bool := (List.range (nh - 3)).all fun e => !(alive nh e).any hasAll

/-- Part `i` of `n`: none of its sets can be finished with the three helpers that are left. -/
def run (nh n i : Nat) : Bool := !part n i (alive nh (nh - 4))

theorem levels_spec {nh : Nat} (h : levels nh = true) :
    ∀ e, e ≤ nh - 4 → 4 ≤ nh → (alive nh e).any hasAll = false := by
  intro e he h4
  have := List.all_eq_true.1 h e (List.mem_range.2 (by omega))
  simpa using this

/-- All parts say "no". -/
def AllParts (nh n : Nat) : Prop := ∀ i, i < n → run nh n i = true

/-- **The answers of the search give the bound.** -/
theorem bound_of_runs {nh n : Nat} (h4 : 4 ≤ nh) (hn : 0 < n) (hl : levels nh = true)
    (hr : AllParts nh n) {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : nh + 8 ≤ m := by
  refine bound_from_parts (d := nh - 4) (n := n) (by omega) hn
    (fun e he => levels_spec hl e he h4) ?_ hm hall
  intro i hi
  have := hr i hi
  unfold run at this
  simpa using this

end Search17
