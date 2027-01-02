-- corrects: oeis-a121639
import Mathlib

/-!
# A121639: 2-cell columns of deco polyominoes, counted on the polyominoes

Source: https://oeis.org/A121639
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A121639 (offset 1): Number of 2-cell columns in all deco polyominoes of height n.
A deco polyomino is a directed column-convex polyomino in which the height, measured along the
diagonal, is attained only in the last column. Data 0, 1, 5, 25, 147, 996, 7668, 66264, 635976,
... Formula section:
  a(1)=0, a(2)=1, a(3)=5, a(n)=na(n-1)+(n-1)!-(n-3)! for n>=4.
  Conjecture D-finite with recurrence a(n) +(-2*n+1)*a(n-1) +n*(n-2)*a(n-2) +(2*n-7)*a(n-3)
  -(n-3)*(n-5)*a(n-4)=0. - R. J. Mathar, Jul 22 2022
Reference: E. Barcucci, A. Del Lungo and R. Pinzani, Deco polyominoes, permutations and random
generation, Theoretical Computer Science 159 (1996), 29-42.

**What is stated.** A polyomino is given by its list of columns from left to right, a column
being a pair (b, l): the l >= 1 cells in rows b, ..., b + l - 1. Such a list is a directed
column-convex polyomino with source cell (0, 0) (`IsDCC`) when the first column starts in row 0
and each column (b', l') right after a column (b, l) has b <= b' <= b + l - 1: each column is a
vertical segment (column-convex), and every cell is reached from the source by north and east
steps inside the polyomino (directed) exactly when these inequalities hold; every directed
column-convex polyomino, translated so that its source cell is (0, 0), has exactly one such list.
The cell (x, y) lies on the (x + y + 1)-th diagonal, so the height measured along the diagonal is
the number of diagonals met, and the highest diagonal met by column x (counted from 0) is that of
its top cell, the (x + b + l)-th (`diagTops`). `IsDeco n P`: the last column meets the n-th
diagonal and every other column only lower ones. There are finitely many deco polyominoes of
height n (n! of them). A 2-cell column is a column (b, 2); a(n) is the total number of 2-cell
columns over the deco polyominoes of height n. The theorem has five conjuncts, all about this
count, in ℤ: a(1) = 0, a(2) = 1, a(3) = 5, the entry's recurrence for n >= 4, and Mathar's
recurrence for n >= 7. As the former edition found, Mathar's recurrence fails at n = 6 (its left
side is 1 there on the data) and holds from n = 7 on; this edition keeps that corrected range.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18901; proof by
@landvaluetaxfan, PR 23816, shortened by @jacksundaynature, PR 31628) takes the entry's recurrence
as the definition of a(n) and proves Mathar's recurrence for n >= 7 for that sequence. This
edition keeps that conjunct (the former edition's coefficients and range word for word) and states
it, with the entry's recurrence, for the number of 2-cell columns of the polyominoes themselves.

**Earlier work.** Barcucci, Del Lungo and Pinzani (1996) introduced deco polyominoes and showed
there are n! of height n. No Lean formalization of deco polyominoes was found (GitHub code search
for deco polyomino in Lean and for A121639, the site's issues and pull requests for A121639, the
public-repository lists); the former edition's Lean proofs are about the recursively defined
sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121639_c2

/-- Consecutive columns of a directed column-convex polyomino. A column is a pair `(b, l)`: the
`l` cells in rows `b, b + 1, ..., b + l - 1` of one column. The column `d = (b', l')` right after
the column `c = (b, l)` is linked to it when `b ≤ b' ≤ b + l - 1`: the bottom cell of `d` has a cell
of `c` on its left, and no cell of `d` lies below the bottom of `c`. -/
def Linked : List (ℕ × ℕ) → Prop
  | c :: d :: t => (c.1 ≤ d.1 ∧ d.1 < c.1 + c.2) ∧ Linked (d :: t)
  | _ => True

/-- The list of columns `P` (from left to right) is a directed column-convex polyomino with source
cell `(0, 0)`: the first column starts in row 0, every column has at least one cell, and
consecutive columns are linked. -/
def IsDCC (P : List (ℕ × ℕ)) : Prop :=
  P.head?.map Prod.fst = some 0 ∧ (∀ c ∈ P, 1 ≤ c.2) ∧ Linked P

/-- Diagonal heights of the columns, the first one having index `i`: the cell `(x, y)` lies on the
diagonal `x + y`, counted as the `(x + y + 1)`-th diagonal (the source cell is on the first); the
highest diagonal met by the column `(b, l)` of index `x` is that of its top cell `(x, b + l - 1)`,
the `(x + b + l)`-th. -/
def diagTops : ℕ → List (ℕ × ℕ) → List ℕ
  | _, [] => []
  | i, c :: t => (i + c.1 + c.2) :: diagTops (i + 1) t

/-- A deco polyomino of height `n`: a directed column-convex polyomino whose height measured along
the diagonal (the number of diagonals it meets) is `n` and is attained only in the last column:
the last column meets the `n`-th diagonal and every other column only lower ones. -/
def IsDeco (n : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  IsDCC P ∧ (diagTops 0 P).getLast? = some n ∧ ∀ h ∈ (diagTops 0 P).dropLast, h < n

/-- A121639: the total number of 2-cell columns (columns `(b, 2)`) over all deco polyominoes
of height `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, P.countP (fun c => c.2 = 2)

/-- The entry's recurrence and Mathar's recurrence (from n = 7 on), for the number of 2-cell
columns of the deco polyominoes. -/

theorem main :
    a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 5 ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) =
      (n : ℤ) * a (n - 1) + ((n - 1).factorial : ℤ) - ((n - 3).factorial : ℤ)) ∧
    (∀ n : ℕ, 7 ≤ n →
      (a n : ℤ) + (-2 * (n : ℤ) + 1) * a (n - 1) + (n : ℤ) * ((n : ℤ) - 2) * a (n - 2) +
        (2 * (n : ℤ) - 7) * a (n - 3) - ((n : ℤ) - 3) * ((n : ℤ) - 5) * a (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a121639_c2
