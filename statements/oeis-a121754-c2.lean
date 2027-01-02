-- corrects: oeis-a121754
import Mathlib

/-!
# A121754: columns ending at an even level in deco polyominoes, counted on the polyominoes

Source: https://oeis.org/A121754
Credit: completing edition by @pankajarm (former edition by @ivillar and @caa1982).

**The entry.** A121754 (offset 1): Number of columns ending at an even level in all deco
polyominoes of height n. A deco polyomino is a directed column-convex polyomino in which the
height, measured along the diagonal, is attained only in the last column. Data 0, 1, 6, 31, 211,
1530, 13086, 120888, 1260792, ... Formula section:
  Recurrence relation: a(n)=(2n-3)a(n-1)-(n-1)(n-3)a(n-2)+(n-2)![n-2+(1/2)(1+(-1)^(n-1))(n-1)]
  for n>=3; a(1)=0, a(2)=1.
  Conjecture D-finite with recurrence 16*(n+1)*a(n) +(-16*n^2-178*n+531)*a(n-1)
  +(-16*n^3+178*n^2-393*n-510)*a(n-2) +(16*n^4+98*n^3-1439*n^2+4222*n-3623)*a(n-3)
  +(-146*n^4+1479*n^3-4483*n^2+3054*n+2841)*a(n-4) +(130*n-311)*(n-6)*(-4+n)^2*a(n-5)=0.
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
b + l. a(n) is the total number of columns ending at an even level over the deco polyominoes of
height n. The theorem has four conjuncts, all about this count, in ℚ: a(1) = 0, a(2) = 1, the
entry's recurrence for n >= 3, and Mathar's recurrence for n >= 6, the range where all terms have
index at least the offset 1, with the coefficients expanded as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 29540; proof by @caa1982,
PR 34268, shortened by @VashaTS, PR 66401, @momiji555, PR 146222, and @A9banian, PR 269764) takes
the entry's recurrence as the definition of a(n) and proves Mathar's recurrence for that
sequence. This edition keeps that conjunct (the former edition's coefficients word for word) and
states it, with the entry's recurrence, for the count on the polyominoes themselves.

**Earlier work.** Barcucci, Del Lungo and Pinzani (1996) introduced deco polyominoes and showed
there are n! of height n. No Lean formalization of deco polyominoes was found (GitHub code search
for deco polyomino in Lean and for A121754, the site's issues and pull requests for A121754, the
public-repository lists); the former edition's Lean proofs are about the recursively defined
sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121754_c2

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

/-- A121754: the total number of columns ending at an even level (the column `(b, l)` ends at
level `b + l`) over all deco polyominoes of height `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, P.countP (fun c => Even (c.1 + c.2))

/-- The entry's recurrence and Mathar's recurrence, for the number of columns of the deco
polyominoes ending at an even level. -/

theorem main :
    (a 1 : ℚ) = 0 ∧ (a 2 : ℚ) = 1 ∧
    (∀ n : ℕ, 3 ≤ n → (a n : ℚ) = (2 * (n : ℚ) - 3) * a (n - 1) - ((n : ℚ) - 1) * ((n : ℚ) - 3) * a (n - 2) +
      ((n - 2).factorial : ℚ) * ((n : ℚ) - 2 + (1 / 2) * (1 + (-1 : ℚ) ^ (n - 1)) * ((n : ℚ) - 1))) ∧
    (∀ n : ℕ, 6 ≤ n →
      (16 + 16 * (n : ℚ)) * (a n : ℚ) + (531 - 178 * (n : ℚ) - 16 * (n : ℚ) ^ 2) * a (n - 1) +
        (-510 - 393 * (n : ℚ) + 178 * (n : ℚ) ^ 2 - 16 * (n : ℚ) ^ 3) * a (n - 2) +
        (-3623 + 4222 * (n : ℚ) - 1439 * (n : ℚ) ^ 2 + 98 * (n : ℚ) ^ 3 + 16 * (n : ℚ) ^ 4) * a (n - 3) +
        (2841 + 3054 * (n : ℚ) - 4483 * (n : ℚ) ^ 2 + 1479 * (n : ℚ) ^ 3 - 146 * (n : ℚ) ^ 4) * a (n - 4) +
        (29856 - 32384 * (n : ℚ) + 12674 * (n : ℚ) ^ 2 - 2131 * (n : ℚ) ^ 3 + 130 * (n : ℚ) ^ 4) * a (n - 5) = 0) := by
  sorry

end OMA.S_oeis_a121754_c2
