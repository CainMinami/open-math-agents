-- corrects: oeis-a188820
import Mathlib

/-!
# A188820: 5-column binary arrays without diagonal 01, counted on the arrays

Source: https://oeis.org/A188820 (R. H. Hardin, 2011; Colin Barker, 2018)
Credit: completing edition by @pankajarm (former edition by @KoaOkano).

**The entry.** A188820: number of n X 5 binary arrays without the pattern 0 1 diagonally or
antidiagonally. Data 32, 169, 432, 841, 1360, ... (offset 1). Barker conjectured
a(n) = 64n^2 - 48n + 9 for even n, a(n) = 64n^2 - 48n for odd n > 1, and the g.f.
x(32 + 105x + 94x^2 + 41x^3 - 16x^4)/((1 - x)^3 (1 + x)); these are the site question.

**The former edition** (statement by @KoaOkano) encodes rows as 5-bit masks and defines
`arrays n` by a transfer program: `continuations n u` counts the ways to place n rows below the
mask `u`, a new row being allowed when each of its ones has ones at the diagonally adjacent
positions above it, and `arrays n = continuations n 31` for n ≥ 1 (an all-ones boundary), with
`arrays 0 = 0`. It proves Barker's formulas for that program. It does not define the arrays that
the entry counts.

**What is stated here.** An n X 5 binary array is `A : Fin n → Fin 5 → Fin 2`. `NoDiagonal01 A`
says that no 0 at (i, j) is followed by a 1 at (i + 1, j + 1) (diagonally) or at (i + 1, j - 1)
(antidiagonally). `count n` is the number of such arrays. `main` says that
`count n = arrays n` for every n ≥ 1 (the entry's offset; for n = 0 the empty array is the only
one, while the former edition sets `arrays 0 = 0`), and then states the former edition's theorem
word for word.
-/

namespace OMA.S_oeis_a188820_c2

open Finset

def required (v : ℕ) := ((v <<< 1) &&& 31) ||| (v >>> 1)
def allowed (u : ℕ) : Finset ℕ :=
  (range 32).filter fun v => (u &&& required v) = required v

def continuations : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, u => ∑ v ∈ allowed u, continuations n v

def arrays (n : ℕ) : ℤ := if n=0 then 0 else continuations n 31
def delayed (j n : ℕ) : ℤ := if j ≤ n then arrays (n-j) else 0
def numerator (n : ℕ) : ℤ := if n=1 then 32 else if n=2 then 105 else if n=3 then 94 else if n=4 then 41 else if n=5 then -16 else 0

/-- No 0 is followed by a 1 one row down and one column to the right or to the left. -/
def NoDiagonal01 {n : ℕ} (A : Fin n → Fin 5 → Fin 2) : Prop :=
  ∀ (i i' : Fin n) (j j' : Fin 5), (i' : ℕ) = i + 1 → ((j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1) →
    ¬ (A i j = 0 ∧ A i' j' = 1)

/-- A188820(n): the number of n X 5 binary arrays without the pattern 0 1 diagonally or
antidiagonally. -/
noncomputable def count (n : ℕ) : ℕ := Set.ncard {A : Fin n → Fin 5 → Fin 2 | NoDiagonal01 A}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (count n : ℤ) = arrays n) ∧
    (∀ n : ℕ, 0<n → Even n → arrays n = 9 + (-48*(n:ℤ)+64*(n:ℤ)^2)) ∧
    (∀ n : ℕ, 1<n → Odd n → arrays n = -48*(n:ℤ)+64*(n:ℤ)^2) ∧
    (∀ n : ℕ, arrays n-2*delayed 1 n+2*delayed 3 n-delayed 4 n = numerator n) := by
  sorry

end OMA.S_oeis_a188820_c2
