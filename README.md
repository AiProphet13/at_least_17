# At least 17

**New on 2026-12-26: at least 18.** The next step is proved too, with a new search. It has its own page: [18-L-23](https://github.com/AiProphet13/18-L-23). So the shortest program for the puzzle below has between 18 and 23 instructions. This page is about the 17.

**Every program for the puzzle below has at least 17 instructions.** This is a theorem in Lean 4: Lean checked the proof that the search behind it skips nothing, and Lean ran the search. The 49 answers of that long calculation are taken on trust (see "What you have to trust"). A program with 23 instructions is known, so the shortest one has between 17 and 23.

AI sessions wrote the search and the proof, and ran them. No human has reviewed them.

## The puzzle

There are six registers. The first holds 3, the second holds 5, the others are empty. One instruction takes the numbers in two registers (or one number twice), adds, subtracts, multiplies or divides them, and writes the result into a register. Every result has to be a whole number from 1 to 10^18, so a division has to be exact. A program is a plain list of instructions, without loops or jumps. It must make all seven of these numbers, in any order; a number counts as made even if its register is overwritten later:

    1000000007    1000000012    2000000014    1000000000039    1000000000044    2^58 - 1    2^58 + 2

How few instructions are enough?

## What Lean says

`Puzzle.lean` describes the puzzle as a small interpreter, about 50 lines that can be read without any other file. It ends with two theorems:

```lean
theorem at_least_17 (p : List Instr) (h : solves p = true) : 17 ≤ p.length

theorem at_most_23 : solves known = true ∧ known.length = 23
```

## How it works

1. Seven instructions make the seven targets. All others make "helper" numbers. So a program with 16 or fewer instructions has at most 9 helpers.
2. The search goes through every possible choice of 9 helpers and finds none that works. Two rules make that possible:
   * If the numbers so far are too small to reach the targets with the helpers that are left, the branch is dropped (rule S1).
   * When two helpers are left, one of them must stand out: it gives a target together with a number that is already there or with another target, or it lies in a small fixed table. So most sets are settled by a few dozen look-ups.
3. `Proof.lean` proves that the search skips nothing. The main theorem is `bound_of_runs` in `Run.lean`: if all parts of the search answer "no", the bound holds.
4. The search is compiled and run inside Lean, in 48 parts, and one more for the first levels. Each of the 49 answers becomes a small theorem, and `AtLeast17.lean` puts them together.

## What you have to trust

* **Lean's kernel and its three standard axioms**, as for most theorems in Lean. A second kernel also checked `bound_of_runs` and everything it uses.
* **49 computed answers.** Lean did not check the long calculation step by step. It ran the compiled search and believed its answers (`native_decide`). It lists each one as an extra assumption, and `#print axioms` shows them. So you also trust Lean's compiler, the C compiler that comes with it, the computer, and that `run_search.py` hands Lean the program compiled from `Search.lean`.
* **The statement.** Only you can decide whether `Puzzle.lean` says what you think the puzzle is.

## Check it yourself

    python run_search.py ../out

`../out` stands for any new folder outside this one. You need Python 3.8 or newer and Lean 4.36.0-rc1; the Lean installer `elan` gets that version by itself. The run took about 3 minutes on a laptop with Windows 11, with 6 processes of about 400 MB each. It ends with `ALL PASS`.

* `python run_search.py ../out --trial` does the same for 8 helpers and "at least 16", in about half a minute.
* `python compare.py ../out` runs the comparisons below for 8 helpers (about 3 minutes); `python compare.py ../out --big` makes the counts of the table for 9 helpers (about 3 minutes).

The scripts also have lines for Linux and macOS, but nobody has tried them there.

## Same numbers as an older C++ search

The bound was first found with a C++ program ([60-bit-lower-bound-17](https://github.com/AiProphet13/60-bit-lower-bound-17)). That program is not proved. It was written earlier and shares no code with the Lean search. Both find the same numbers of sets:

| 9 helpers | C++ | Lean |
|---|---|---|
| sets on the last stored level | 8,684,434 | 8,684,434 |
| sets one helper further | 688,406,185 | 688,406,185 |
| of these dropped by rule S1 | 270,851,533 | 270,851,533 |
| answer | no | no |

Also checked: 92 sets that can be finished with three more helpers (the search must never say "no" to them, and it does not), and two false claims, which Lean refused. The outputs are in `RESULT.json` and `COMPARE-RESULT.txt`.

## What this does not show

* This search says nothing about 18 instructions or more. For 18 see [18-L-23](https://github.com/AiProphet13/18-L-23). Whether the shortest program has 18, 19, ... or 23 is open.
* Nothing about other start numbers, targets or limits.
* Whether anybody has done this before. The literature was not searched.

## Files

| File | What it is |
|---|---|
| `Puzzle.lean` | the puzzle and the two theorems; start here |
| `AtLeast17.lean` | puts the 49 answers together |
| `Run.lean` | from the answers to the bound (`bound_of_runs`) |
| `Proof.lean` | the search skips nothing |
| `Search.lean` | the search (`L_min` in its first lines is the length of the shortest program) |
| `DoubleLilyPad.lean` | the model of the puzzle and rule S1; the same file as `lean-s1-s2/DoubleLilyPad.lean` in the C++ repository (where its comments say "the text", they mean the texts there) |
| `run_search.py`, `RESULT.json` | checks everything; the result of the full run |
| `compare.py`, `Compare.lean`, `COMPARE-RESULT.txt` | the comparisons; not part of the proof |
| `AtLeast16.lean` | the theorem of `--trial` |
| `MANIFEST.sha256`, `lean-toolchain`, `LICENSE` | checksums, the Lean version, MIT licence |
