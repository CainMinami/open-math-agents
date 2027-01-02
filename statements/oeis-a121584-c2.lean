-- corrects: oeis-a121584
import Mathlib

/-!
# A121584: cells in columns 1 and 2 of deco polyominoes, counted on the polyominoes

Source: https://oeis.org/A121584
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A121584 (offset 1): Number of cells in columns 1 and 2 of all deco polyominoes of
height n. A deco polyomino is a directed column-convex polyomino in which the height, measured
along the diagonal, is attained only in the last column. Data 1, 4, 18, 93, 569, 4074, 33336,
306035, 3111771, ... Formula section:
  a(1)=1, a(2)=4, a(n)=[(2n-3)a(n-1)-(n-1)a(n-2)]/(n-2) + (1/2)(2n^3-9n^2+17n-16)(n-1)!/(n-2)
  for n>=3.
  Conjecture D-finite with recurrence 14*(-n+1)*a(n) +(14*n^2+1731*n-6995)*a(n-1)
  +3*(-577*n^2+480*n+7243)*a(n-2) +2*(2781*n^2-11952*n+6004)*a(n-3)
  +(-5987*n^2+36181*n-54220)*a(n-4) +2*(1071*n-3433)*(n-4)*a(n-5)=0. - R. J. Mathar, Jul 26 2022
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
height n (n! of them). The cells in columns 1 and 2 of P are counted by the sum of the lengths of
its first two columns (only the first when P has one column); a(n) is their total over the deco
polyominoes of height n. The theorem has four conjuncts, all about this count, in ℚ: a(1) = 1,
a(2) = 4, the entry's recurrence for n >= 3, and Mathar's recurrence for n >= 6, the range where
all terms have index at least the offset 1, with the coefficients expanded as in the former
edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 19074; proof by @ivillar,
PR 24449, shortened by @jacksundaynature, PR 38780, and @xdaybreakerx, PR 125594) takes the
entry's recurrence as the definition of a(n) and proves Mathar's recurrence for that sequence.
This edition keeps that conjunct (the former edition's coefficients word for word) and states it,
with the entry's recurrence, for the count on the polyominoes themselves.

**Earlier work.** Barcucci, Del Lungo and Pinzani (1996) introduced deco polyominoes and showed
there are n! of height n. No Lean formalization of deco polyominoes was found (GitHub code search
for deco polyomino in Lean and for A121584, the site's issues and pull requests for A121584, the
public-repository lists); the former edition's Lean proofs are about the recursively defined
sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121584_c2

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

/-- A121584: the total number of cells in the first two columns (the sum of the lengths of the
first two entries of the list of columns) over all deco polyominoes of height `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, ((P.take 2).map Prod.snd).sum

/-- The entry's recurrence and Mathar's recurrence, for the number of cells in the first two
columns of the deco polyominoes. -/

theorem main :
    (a 1 : ℚ) = 1 ∧ (a 2 : ℚ) = 4 ∧
    (∀ n : ℕ, 3 ≤ n → (a n : ℚ) =
      ((2 * (n : ℚ) - 3) * a (n - 1) - ((n : ℚ) - 1) * a (n - 2)) / ((n : ℚ) - 2) +
        (1 / 2) * (2 * (n : ℚ) ^ 3 - 9 * (n : ℚ) ^ 2 + 17 * (n : ℚ) - 16) *
          ((n - 1).factorial : ℚ) / ((n : ℚ) - 2)) ∧
    (∀ n : ℕ, 6 ≤ n →
      (14 - 14 * (n : ℚ)) * (a n : ℚ) + (-6995 + 1731 * (n : ℚ) + 14 * (n : ℚ) ^ 2) * a (n - 1) +
        (21729 + 1440 * (n : ℚ) - 1731 * (n : ℚ) ^ 2) * a (n - 2) +
        (12008 - 23904 * (n : ℚ) + 5562 * (n : ℚ) ^ 2) * a (n - 3) +
        (-54220 + 36181 * (n : ℚ) - 5987 * (n : ℚ) ^ 2) * a (n - 4) +
        (27464 - 15434 * (n : ℚ) + 2142 * (n : ℚ) ^ 2) * a (n - 5) = 0) := by
  sorry

end OMA.S_oeis_a121584_c2
