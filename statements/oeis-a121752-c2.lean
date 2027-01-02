-- corrects: oeis-a121752
import Mathlib

/-!
# A121752: columns ending at an odd level in deco polyominoes, counted on the polyominoes

Source: https://oeis.org/A121752
Credit: completing edition by @pankajarm (former edition by @ivillar and @caa1982).

**The entry.** A121752 (offset 1): Number of columns ending at an odd level in all deco
polyominoes of height n. A deco polyomino is a directed column-convex polyomino in which the
height, measured along the diagonal, is attained only in the last column. Data 1, 2, 7, 39, 235,
1746, 14166, 132408, 1341432, ... Formula section:
  Recurrence relation: a(n)=(2n-3)a(n-1)-(n-1)(n-3)a(n-2)+(n-2)!(n*floor(n/2)-(n-2)*floor((n-1)/2)-1);
  a[1]=1, a[2]=2.
  Conjecture D-finite with recurrence (-460*n+1223)*a(n) +(460*n^2+460*n-5569)*a(n-1)
  +(460*n^3-3826*n^2+7853*n+1313)*a(n-2) +(-460*n^4+1840*n^3+5501*n^2-31045*n+31726)*a(n-3)
  +(1223*n^4-13205*n^3+45787*n^2-51389*n+558)*a(n-4) -2*(426*n-1111)*(n-6)*(n-4)^2*a(n-5)=0.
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
b + l. a(n) is the total number of columns ending at an odd level over the deco polyominoes of
height n. The theorem has four conjuncts, all about this count, in ℚ: a(1) = 1, a(2) = 2, the
entry's recurrence for n >= 3 (floor(n/2) and floor((n-1)/2) are natural-number quotients), and
Mathar's recurrence for n >= 6, the range where all terms have index at least the offset 1, with
the coefficients expanded as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 29565; proof by @caa1982,
PR 34322, shortened by @VashaTS, PR 66347) takes the entry's recurrence as the definition of a(n)
and proves Mathar's recurrence for that sequence. This edition keeps that conjunct (the former
edition's coefficients word for word) and states it, with the entry's recurrence, for the count
on the polyominoes themselves.

**Earlier work.** Barcucci, Del Lungo and Pinzani (1996) introduced deco polyominoes and showed
there are n! of height n. No Lean formalization of deco polyominoes was found (GitHub code search
for deco polyomino in Lean and for A121752, the site's issues and pull requests for A121752, the
public-repository lists); the former edition's Lean proofs are about the recursively defined
sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121752_c2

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

/-- A121752: the total number of columns ending at an odd level (the column `(b, l)` ends at
level `b + l`) over all deco polyominoes of height `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, P.countP (fun c => Odd (c.1 + c.2))

/-- The entry's recurrence and Mathar's recurrence, for the number of columns of the deco
polyominoes ending at an odd level. -/

theorem main :
    (a 1 : ℚ) = 1 ∧ (a 2 : ℚ) = 2 ∧
    (∀ n : ℕ, 3 ≤ n → (a n : ℚ) = (2 * (n : ℚ) - 3) * a (n - 1) - ((n : ℚ) - 1) * ((n : ℚ) - 3) * a (n - 2) +
      ((n - 2).factorial : ℚ) * ((n : ℚ) * ((n / 2 : ℕ) : ℚ) - ((n : ℚ) - 2) * (((n - 1) / 2 : ℕ) : ℚ) - 1)) ∧
    (∀ n : ℕ, 6 ≤ n →
      (1223 - 460 * (n : ℚ)) * (a n : ℚ) + (-5569 + 460 * (n : ℚ) + 460 * (n : ℚ) ^ 2) * a (n - 1) +
        (1313 + 7853 * (n : ℚ) - 3826 * (n : ℚ) ^ 2 + 460 * (n : ℚ) ^ 3) * a (n - 2) +
        (31726 - 31045 * (n : ℚ) + 5501 * (n : ℚ) ^ 2 + 1840 * (n : ℚ) ^ 3 - 460 * (n : ℚ) ^ 4) * a (n - 3) +
        (558 - 51389 * (n : ℚ) + 45787 * (n : ℚ) ^ 2 - 13205 * (n : ℚ) ^ 3 + 1223 * (n : ℚ) ^ 4) * a (n - 4) +
        (-213312 + 224000 * (n : ℚ) - 85636 * (n : ℚ) ^ 2 + 14150 * (n : ℚ) ^ 3 - 852 * (n : ℚ) ^ 4) * a (n - 5) = 0) := by
  sorry

end OMA.S_oeis_a121752_c2
