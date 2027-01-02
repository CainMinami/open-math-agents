-- corrects: oeis-a121553
import Mathlib

/-!
# A121553: total area of all deco polyominoes of height n, on the polyominoes

Source: https://oeis.org/A121553
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A121553 (offset 1): Total area of all deco polyominoes of height n. A deco
polyomino is a directed column-convex polyomino in which the height, measured along the
diagonal, is attained only in the last column. Data 1, 4, 20, 122, 874, 7164, 65988, 674064, ...
Formula section:
  a(1)=1; a(n)=n*a(n-1)+(n-1)!*[1+n(n-1)/2] for n>=2 (see Barcucci et al. reference, p. 34).
  a(n)=n![n(n-1)/4 + 1/1 + 1/2 + ... +1/n]. - Emeric Deutsch, Apr 06 2008
  Conjecture D-finite with recurrence a(n) +(-2*n-3)*a(n-1) +(n^2+4*n-3)*a(n-2)
  +2*(-n^2+n+3)*a(n-3) +2*(n-3)^2*a(n-4)=0. - R. J. Mathar, Jul 22 2022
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
height n (n! of them); the area of P is the sum of its column lengths, and a(n) is the total area.
The theorem has four conjuncts, all about this count: (i) a(1) = 1, (ii) the entry's first-order
recurrence for n >= 2 (with 1 + C(n, 2) = 1 + n(n-1)/2, in ℤ), (iii) Deutsch's closed form for
n >= 1 (the offset), in ℚ, (iv) Mathar's recurrence for n >= 5, in ℤ, the range where all five
terms have index at least the offset 1.

**Earlier edition.** The former edition (statement by @ivillar, site PR 10681; proof by @ivillar,
PR 29550, shortened by @jeanibarz, PR 119335) takes the first-order recurrence (ii) as the
definition of a(n) and proves Mathar's recurrence for that sequence. This edition keeps Mathar's
recurrence (conjunct (iv), the former edition's coefficients word for word) and states it, with
(ii) and Deutsch's formula (iii), for the total area of the polyominoes themselves.

**Earlier work.** Barcucci, Del Lungo and Pinzani (1996) introduced deco polyominoes, showed there
are n! of height n and gave the recurrence (ii) (the entry cites p. 34); Deutsch's formula is
recorded in the entry (2008). No Lean formalization of deco polyominoes was found (GitHub code
search for deco polyomino in Lean and for A121553, the site's issues and pull requests for
A121553, the public-repository lists); the former edition's Lean proofs are about the
recursively defined sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121553_c2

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

/-- A121553: the total area (number of cells, the sum of the column lengths) of all deco
polyominoes of height `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, (P.map Prod.snd).sum

/-- The entry's first-order recurrence, Deutsch's closed form and Mathar's recurrence, for the
total area of the deco polyominoes. -/

theorem main :
    a 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) =
      (n : ℤ) * a (n - 1) + ((n - 1).factorial : ℤ) * (1 + (n.choose 2 : ℤ))) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (n.factorial : ℚ) *
      ((n : ℚ) * ((n : ℚ) - 1) / 4 + ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k)) ∧
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) + (-2 * (n : ℤ) - 3) * a (n - 1) + ((n : ℤ) ^ 2 + 4 * n - 3) * a (n - 2) +
        2 * (-(n : ℤ) ^ 2 + n + 3) * a (n - 3) + 2 * ((n : ℤ) - 3) ^ 2 * a (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a121553_c2
