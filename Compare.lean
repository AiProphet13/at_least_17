/-
Counts and test cases for `compare.py`.  Nothing here is part of the proof.

  compare tally NH N I      part I of N of the last stored level with NH helpers: how many sets, how
                            many sets one helper further, how many of these does the rule S1 drop, ...
  compare sets FILE N I     every N-th line of FILE, starting with line I: a set with three helpers
                            left; what does the search say about it, "maybe" (true) or "no" (false)?
-/
import Search

open Search17 DoubleLilyPad Std

structure Tally where
  children : Nat := 0
  dropped : Nat := 0
  quick : Nat := 0
  exact : Nat := 0
  yes : Nat := 0

/-- What `fast` does with the set `K`, counted. -/
def tally (s : Tally) (K : Key) : Tally :=
  let nx := nextS K
  let free := noT K
  let s := { s with
    children := s.children + nx.size
    dropped := nx.fold (fun c h => if free && Nat.blt (maxL (h :: K)) 813 then c + 1 else c) s.dropped }
  let whole := fun (s : Tally) => { s with yes := s.yes + (if slow3 K then 1 else 0) }
  if pre K then
    let d0 := dl K 0
    let d1 := dl K 1
    let d2 := dl K 2
    let b := buildD d0 d1 d2
    let lo := minL d0 (minL d1 (minL d2 fixMin))
    if b.2 || nx.any (fun h => b.1.contains h || fixS.contains h) then whole s
    else
      let low := Nat.blt (maxL K) 813
      nx.fold (fun s h =>
        if low && Nat.blt h 813 then s
        else
          let s := { s with quick := s.quick + 1 }
          if loud K nx b.1 lo h then
            { s with exact := s.exact + 1, yes := s.yes + (if two (h :: K) then 1 else 0) }
          else s) s
  else whole s

def main (args : List String) : IO UInt32 := do
  match args with
  | ["tally", nh, n, i] =>
    let nh := nh.toNat!; let n := n.toNat!; let i := i.toNat!
    let S := gather (fun P h => cls n P h == i) 3 (alive nh (nh - 4))
    let t := S.fold tally {}
    IO.println s!"tally {S.size} {t.children} {t.dropped} {t.quick} {t.exact} {t.yes}"
    return 0
  | ["sets", file, n, i] =>
    let lines ← IO.FS.lines file
    let mut j := i.toNat!
    while j < lines.size do
      match lines[j]!.splitOn " " with
      | kind :: ks => IO.println s!"set {kind} {fast (norm (ks.map String.toNat!))}"
      | [] => pure ()
      j := j + n.toNat!
    return 0
  | _ => IO.println "compare tally NH N I | compare sets FILE N I"; return 1
