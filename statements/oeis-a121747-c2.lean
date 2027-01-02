-- corrects: oeis-a121747
import Mathlib

/-!
# A121747: columns of odd length of deco polyominoes, counted on the polyominoes

Source: https://oeis.org/A121747
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A121747 (offset 1): Number of columns of odd length in all deco polyominoes of
height n. A deco polyomino is a directed column-convex polyomino in which the height, measured
along the diagonal, is attained only in the last column. Data 1, 2, 8, 44, 262, 1938, 15600,
145086, 1461888, ... Formula section:
  a(n) = Sum_{k=0..n} k * A121745(n,k).
  Recurrence relation: a(n)=n*a[n-1]-d(n-1)+(n-1)!*floor(n/2) for n>=2, a(1)=1, where d(1)=1,
  d(2)=0, d(2n)=3!+5!+...+(2n-1)!, d(2n+1)=-d(2n).
  Conjecture D-finite with recurrence (-9*n+38)*a(n) +3*(3*n^2-19*n+27)*a(n-1)
  +(9*n^3-37*n^2-24*n+127)*a(n-2) +(-9*n^4+102*n^3-392*n^2+525*n-85)*a(n-3)
  -(n-3)*(28*n^3-223*n^2+510*n-237)*a(n-4) -(19*n-15)*(n-3)*(n-4)^2*a(n-5)=0.
  - R. J. Mathar, Jul 2022
References: E. Barcucci, S. Brunetti and F. Del Ristoro, Succession rules and deco polyominoes,
Theoret. Informatics Appl. 34 (2000), 1-14; E. Barcucci, A. Del Lungo and R. Pinzani, Deco
polyominoes, permutations and random generation, Theoretical Computer Science 159 (1996), 29-42.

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
height n (n! of them). a(n) is the total number of columns with an odd number of cells over the
deco polyominoes of height n. The sequence d is the entry's, d(1) = 1, d(n + 2) = d(n) + (n + 1)!
for even n and d(n + 2) = -d(n + 1) for odd n (so d(2) = 0, d(2n) = 3! + 5! + ... + (2n-1)!,
d(2n+1) = -d(2n)), with the former edition's auxiliary value d(0) = -1 that gives d(2) = 0. The
theorem has three conjuncts, all about this count, in ℤ: a(1) = 1, the entry's recurrence for
n >= 2 (floor(n/2) is the natural-number quotient n / 2), and Mathar's recurrence for n >= 6, the
range where all terms have index at least the offset 1, with the coefficients expanded as in the
former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 19116; proof by @ivillar,
PR 24501, shortened by @jacksundaynature, PR 38783, and @frank-embleton, PR 137429) takes the
entry's recurrence as the definition of a(n) and proves Mathar's recurrence for that sequence.
This edition keeps that conjunct (the former edition's coefficients word for word) and states it,
with the entry's recurrence, for the number of odd columns of the polyominoes themselves.

**Earlier work.** The recurrence is from the entry (Barcucci, Brunetti and Del Ristoro studied
deco polyominoes by succession rules, 2000). No Lean formalization of deco polyominoes was found
(GitHub code search for deco polyomino in Lean and for A121747, the site's issues and pull requests
for A121747, the public-repository lists); the former edition's Lean proofs are about the
recursively defined sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a121747_c2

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

/-- The entry's auxiliary sequence: d(1) = 1, d(n + 2) = d(n) + (n + 1)! for even n and
d(n + 2) = -d(n + 1) for odd n, so d(2) = 0, d(2n) = 3! + 5! + ... + (2n-1)!, d(2n+1) = -d(2n)
(d(0) = -1 is an auxiliary value, as in the former edition). -/
def d : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | (n + 2) => if n % 2 = 0 then d n + ((n + 1).factorial : ℤ) else -(d (n + 1))

/-- A121747: the total number of columns with an odd number of cells over all deco polyominoes
of height `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, P.countP (fun c => Odd c.2)

/-- The entry's recurrence and Mathar's recurrence, for the number of odd columns of the deco
polyominoes. -/

theorem main :
    a 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) =
      (n : ℤ) * a (n - 1) - d (n - 1) + ((n - 1).factorial : ℤ) * ((n / 2 : ℕ) : ℤ)) ∧
    (∀ n : ℕ, 6 ≤ n →
      (38 - 9 * (n : ℤ)) * a n + (81 - 57 * (n : ℤ) + 9 * (n : ℤ) ^ 2) * a (n - 1) +
        (127 - 24 * (n : ℤ) - 37 * (n : ℤ) ^ 2 + 9 * (n : ℤ) ^ 3) * a (n - 2) +
        (-85 + 525 * (n : ℤ) - 392 * (n : ℤ) ^ 2 + 102 * (n : ℤ) ^ 3 - 9 * (n : ℤ) ^ 4) * a (n - 3) +
        (-711 + 1767 * (n : ℤ) - 1179 * (n : ℤ) ^ 2 + 307 * (n : ℤ) ^ 3 - 28 * (n : ℤ) ^ 4) * a (n - 4) +
        (-720 + 1512 * (n : ℤ) - 925 * (n : ℤ) ^ 2 + 224 * (n : ℤ) ^ 3 - 19 * (n : ℤ) ^ 4) * a (n - 5) = 0) := by
  sorry

end OMA.S_oeis_a121747_c2
