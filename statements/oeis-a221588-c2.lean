-- corrects: oeis-a221588
import Mathlib

/-!
# Equality maps on four-color grids of width three, OEIS A221588

Source: https://oeis.org/A221588 (R. H. Hardin, Jan 20 2013; Colin Barker, Aug 09 2018, etc.,
array A221590).

Parent issue: `statements/oeis-a221588.lean` (PR #41955, flagged 2026-12-15; no `Credit:`
header in parent file) defines `a n` via a 135-state frontier bitmask automaton
(`shape`, `representative`, `boundary`, `marked`, `start`, `edge`, `advance`, `finish`,
`continuations`) without defining the set of realizable `n × 3` binary 'equals one' maps
over four-colorings or proving that the automaton counts them exactly.

What is stated here (in `theorem main`):
1. Parent statement verbatim:
   - `∀ n : ℕ, (a n : ℤ) - 12 * (a (n - 1) : ℤ) + 32 * (a (n - 2) : ℤ) = numerator n`;
   - `∀ n : ℕ, 5 ≤ n → a n + 169 * 2 ^ (2 * n - 7) = 8 ^ n`;
   - `∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 12 * (a (n - 1) : ℤ) - 32 * (a (n - 2) : ℤ)`.
2. Direct combinatorial definition (`Grid n`, `kingNeighbors`, `sameCount`, `eqOneMap`,
   `realCount`, and offset-1 `realCountPos`):
   - `eqOneMap n g` marks cell `(i, j)` as `true` iff exactly one of its king-move
     neighbors `(i', j') ≠ (i, j)` with `|i' - i| ≤ 1` and `|j' - j| ≤ 1` has the same
     color in `g : Fin n → Fin 3 → Fin 4`;
   - `realCount n` is the cardinality of `Finset.univ.image (eqOneMap n)`;
   - `realCount n = a n` for every `n ≥ 1`, and `realCountPos n = a n` for every `n : ℕ`;
   - the generating-function coefficient identity, closed form `8^n - 169 * 2^(2n-7)`
     for `n ≥ 5`, and recurrence for `n ≥ 7` stated directly for `realCount` /
     `realCountPos`.

Conventions: `n = 0` yields the unique empty grid map (`realCount 0 = 1`), whereas
OEIS A221588 starts at offset `1` (`a 0 = 0`), so `realCountPos 0 = 0` matches `a 0`.
Not covered: other widths of the array OEIS A221590.

Credit: @yhay81
-/

namespace OMA.S_oeis_a221588_c2

/-- A four-coloring of an `n × 3` grid. -/
abbrev Grid (n : ℕ) : Type := Fin n → Fin 3 → Fin 4

/-- King-move neighbors of cell `(i, j)` inside the `n × 3` grid. -/
def kingNeighbors (n : ℕ) (i : Fin n) (j : Fin 3) : Finset (Fin n × Fin 3) :=
  Finset.univ.filter fun p =>
    p ≠ (i, j) ∧ ((p.1.val : ℤ) - (i.val : ℤ)).natAbs ≤ 1 ∧
      ((p.2.val : ℤ) - (j.val : ℤ)).natAbs ≤ 1

/-- Number of king-move neighbors of `(i, j)` sharing its color in `g`. -/
def sameCount {n : ℕ} (g : Grid n) (i : Fin n) (j : Fin 3) : ℕ :=
  ((kingNeighbors n i j).filter fun p => g p.1 p.2 = g i j).card

/-- Binary 'equals one' map induced by a four-coloring `g`. -/
def eqOneMap (n : ℕ) (g : Grid n) : Fin n → Fin 3 → Bool :=
  fun i j => decide (sameCount g i j = 1)

/-- Number of distinct `n × 3` binary 'equals one' maps realized by four-colorings. -/
def realCount (n : ℕ) : ℕ :=
  (Finset.univ.image (eqOneMap n)).card

/-- Offset-1 version matching `a 0 = 0`. -/
def realCountPos (n : ℕ) : ℕ :=
  if n = 0 then 0 else realCount n

structure Row where
  l : ℕ
  m : ℕ
  r : ℕ
deriving DecidableEq

def row4 (code : ℕ) : Row := ⟨code % 4, (code / 4) % 4, (code / 16) % 4⟩

def shape (v : Row) : ℕ :=
  if v.l = v.m then (if v.m = v.r then 0 else 1)
  else if v.l = v.r then 2 else if v.m = v.r then 3 else 4

def representative : ℕ → Row
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨0,0,1⟩
  | 2 => ⟨0,1,0⟩
  | 3 => ⟨0,1,1⟩
  | _ => ⟨0,1,2⟩

def hit (a b : ℕ) : ℕ := if a=b then 1 else 0

def across (current : Row) : Option Row → Row
  | none => ⟨0,0,0⟩
  | some p =>
    ⟨hit current.l p.l + hit current.l p.m,
     hit current.m p.l + hit current.m p.m + hit current.m p.r,
     hit current.r p.m + hit current.r p.r⟩

def boundary (previous : Option Row) (current : Row) : ℕ :=
  let a := across current previous
  let lm := hit current.l current.m
  let mr := hit current.m current.r
  27*shape current + min 2 (lm+a.l) + 3*min 2 (lm+mr+a.m) + 9*min 2 (mr+a.r)

def marked (s : ℕ) (following : Option Row) : ℕ :=
  let a := across (representative (s/27)) following
  hit (s%3+a.l) 1 + 2*hit ((s/3)%3+a.m) 1 + 4*hit ((s/9)%3+a.r) 1

def start : ℕ := (List.range 64).foldl (fun mask r => mask ||| (1 <<< boundary none (row4 r))) 0

def edge (s b : ℕ) : ℕ :=
  let current := representative (s/27)
  (List.range 64).foldl (fun mask r =>
    let next := row4 r
    if marked s (some next) = b then mask ||| (1 <<< boundary (some current) next)
    else mask) 0

def cells (front : ℕ) : List ℕ := (List.range 135).filter fun s => front.testBit s

def advance (f : ℕ → ℕ → ℕ) (front b : ℕ) : ℕ :=
  ((cells front).map fun s => f s b).foldl (· ||| ·) 0

def finish (front : ℕ) : ℕ :=
  ((List.range 8).filter fun b => (cells front).any fun s => marked s none == b).length

def continuations : ℕ → ℕ → ℕ
  | 0,front => finish front
  | t+1,front => ∑ b ∈ Finset.range 8, continuations t (advance edge front b)

def a : ℕ → ℕ
  | 0 => 0
  | n+1 => continuations n start

def numerator (n : ℕ) : ℤ := ([0,4,-8,66,24,-328,64] : List ℤ).getD n 0

theorem main :
    (∀ n : ℕ, (a n : ℤ) - 12*(a (n-1):ℤ) + 32*(a (n-2):ℤ) = numerator n) ∧
    (∀ n : ℕ, 5 ≤ n → a n + 169*2^(2*n-7) = 8^n) ∧
    (∀ n : ℕ, 7 ≤ n → (a n:ℤ) = 12*(a (n-1):ℤ) - 32*(a (n-2):ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → realCount n = a n) ∧
    (∀ n : ℕ, realCountPos n = a n) ∧
    (∀ n : ℕ, (realCountPos n : ℤ) - 12*(realCountPos (n-1):ℤ) + 32*(realCountPos (n-2):ℤ) = numerator n) ∧
    (∀ n : ℕ, 5 ≤ n → realCount n + 169*2^(2*n-7) = 8^n) ∧
    (∀ n : ℕ, 7 ≤ n → (realCount n:ℤ) = 12*(realCount (n-1):ℤ) - 32*(realCount (n-2):ℤ)) := by
  sorry

end OMA.S_oeis_a221588_c2
