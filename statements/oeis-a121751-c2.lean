-- corrects: oeis-a121751
import Mathlib

/-!
# A121751: deco polyominoes with all columns ending at an even level, counted on the polyominoes

Source: https://oeis.org/A121751
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A121751 (offset 1): Number of deco polyominoes of height n in which all columns
end at an even level. A deco polyomino is a directed column-convex polyomino in which the height,
measured along the diagonal, is attained only in the last column. Data 0, 1, 2, 4, 14, 44, 194,
812, 4362, ... Formula section:
  Recurrence relation: a(n)=2floor((n-1)/2)a(n-1)-[floor((n-1)/2)floor((n-2)/2)-1]a(n-2) for
  n>=3, a(1)=0, a(2)=1.
  Conjecture D-finite with recurrence +256*a(n) -384*a(n-1) +16*(-8*n^2+40*n-67)*a(n-2)
  +16*(8*n^2-54*n+87)*a(n-3) +4*(4*n^4-56*n^3+242*n^2-304*n-21)*a(n-4)
  +4*(-2*n^4+38*n^3-249*n^2+647*n-554)*a(n-5) +(n-4)*(n-8)*(n^2-12*n+31)*a(n-6)=0.
  - R. J. Mathar, Jul 26 2022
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
height n (n! of them). The levels are the horizontal lines y = 0, 1, 2, ... of the grid (the
source cell lies between levels 0 and 1); the column (b, l) starts at level b and ends at level
b + l. a(n) is the number of deco polyominoes of height n all of whose columns end at an even
level. The theorem has four conjuncts, all about this count, in ℤ: a(1) = 0, a(2) = 1, the
entry's recurrence for n >= 3 (the floors are natural-number quotients), and Mathar's recurrence
for n >= 7, the range where all terms have index at least the offset 1, with the coefficients
expanded as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 19063; proof by @ivillar,
PR 24440, shortened by @jacksundaynature, PR 39141, and @yinuoenochwang, PR 218283) takes the
entry's recurrence as the definition of a(n) and proves Mathar's recurrence for that sequence.
This edition keeps that conjunct (the former edition's coefficients word for word) and states it,
with the entry's recurrence, for the number of polyominoes itself.

**Earlier work.** Barcucci, Del Lungo and Pinzani (1996) introduced deco polyominoes and showed
there are n! of height n. No Lean formalization of deco polyominoes was found (GitHub code search
for deco polyomino in Lean and for A121751, the site's issues and pull requests for A121751, the
public-repository lists); the former edition's Lean proofs are about the recursively defined
sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121751_c2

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

/-- A121751: the number of deco polyominoes of height `n` all of whose columns end at an even
level (the column `(b, l)` ends at level `b + l`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {P : List (ℕ × ℕ) | IsDeco n P ∧ ∀ c ∈ P, Even (c.1 + c.2)}

/-- The entry's recurrence and Mathar's recurrence, for the number of deco polyominoes all of
whose columns end at an even level. -/

theorem main :
    a 1 = 0 ∧ a 2 = 1 ∧
    (∀ n : ℕ, 3 ≤ n → (a n : ℤ) = 2 * (((n - 1) / 2 : ℕ) : ℤ) * a (n - 1) -
      ((((n - 1) / 2 : ℕ) : ℤ) * (((n - 2) / 2 : ℕ) : ℤ) - 1) * a (n - 2)) ∧
    (∀ n : ℕ, 7 ≤ n →
      (256) * (a n : ℤ) + (-384) * a (n - 1) +
        (-1072 + 640 * (n : ℤ) - 128 * (n : ℤ) ^ 2) * a (n - 2) +
        (1392 - 864 * (n : ℤ) + 128 * (n : ℤ) ^ 2) * a (n - 3) +
        (-84 - 1216 * (n : ℤ) + 968 * (n : ℤ) ^ 2 - 224 * (n : ℤ) ^ 3 + 16 * (n : ℤ) ^ 4) * a (n - 4) +
        (-2216 + 2588 * (n : ℤ) - 996 * (n : ℤ) ^ 2 + 152 * (n : ℤ) ^ 3 - 8 * (n : ℤ) ^ 4) * a (n - 5) +
        (992 - 756 * (n : ℤ) + 207 * (n : ℤ) ^ 2 - 24 * (n : ℤ) ^ 3 + (n : ℤ) ^ 4) * a (n - 6) = 0) := by
  sorry

end OMA.S_oeis_a121751_c2
