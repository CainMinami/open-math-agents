-- corrects: oeis-a007808
import Mathlib

/-!
# A007808: directed column-convex polyominoes of height n, counted on the polyominoes

Source: https://oeis.org/A007808
Credit: completing edition by @pankajarm (former edition by @Volkopat).

**The entry.** A007808 (offset 0): Number of directed column-convex polyominoes of height n:
a(k+1)=(k+1)*a(k)+(a(1)+...+a(k)). Data 1, 1, 3, 13, 69, 431, 3103, 25341, 231689, ...
Formula section:
  Conjectures: E.g.f.: 1 + (-(x^2+1)*exp(-x)+1)*exp(x)/(-1+x)^2; a(n) = round(n!*n*(exp(1)-2))
  for n >= 1. - Simon Plouffe, Dec 08 2009 [Corrected by Alper Ferudun, Oct 19 2026]
References: E. Barcucci, A. Del Lungo and R. Pinzani, Deco polyominoes, permutations and random
generation, Theoretical Computer Science 159 (1996), 29-42; E. Barcucci, A. Del Lungo,
R. Pinzani and R. Sprugnoli, La hauteur des polyominos dirigés verticalement convexes, Actes du
31e Séminaire Lotharingien de Combinatoire (linked from the entry).

**What is stated.** A polyomino is given by its list of columns from left to right, a column
being a pair (b, l): the l >= 1 cells in rows b, ..., b + l - 1. Such a list is a directed
column-convex polyomino with source cell (0, 0) (`IsDCC`) when the first column starts in row 0
and each column (b', l') right after a column (b, l) has b <= b' <= b + l - 1: each column is a
vertical segment (column-convex), and every cell is reached from the source by north and east
steps inside the polyomino (directed) exactly when these inequalities hold; every directed
column-convex polyomino, translated so that its source cell is (0, 0), has exactly one such list.
The height is measured along the diagonal, as in the two papers above: the cell (x, y) lies on
the (x + y + 1)-th diagonal, the highest diagonal met by column x (counted from 0) is that of its
top cell, the (x + b + l)-th (`diagTops`), and the height `dheight P` is the largest of these
(0 for the empty list). There are finitely many directed column-convex polyominoes of each height
n >= 1 (the polyominoes with vertical height bounded are infinitely many, so the entry's height
is the diagonal one; with it the count gives the entry's data). a(n) counts the lists that are
empty or directed column-convex with dheight n: the empty polyomino is the only one of height 0,
which gives the entry's a(0) = 1. The theorem has five conjuncts, all about this count:
a(0) = 1, a(1) = 1, the recurrence of the entry's name for every k (at k = 0 the sum is empty
and it reads a(1) = a(0)), and Plouffe's two corrected conjectures, word for word as in the
former edition.

**Earlier edition.** The former edition (statement by @Volkopat, site PR 19053; proof by
@Volkopat, PR 24437, shortened by @matheusjunior, PR 135424, and @Pierren393, PR 234413) takes the recurrence of the name, with
a(0) = a(1) = 1, as the definition of a(n) and proves Plouffe's two conjectures for that sequence.
This edition keeps those conjuncts and states them, with the recurrence, for the number of
polyominoes itself.

**Earlier work.** Barcucci, Del Lungo, Pinzani and Sprugnoli counted these polyominoes by their
height. No Lean formalization of directed column-convex polyominoes by height was found (GitHub
code search for directed column-convex polyominoes in Lean and for A007808, the site's issues and
pull requests for A007808, the public-repository lists); the former edition's Lean proofs are about
the recursively defined sequence. New here is only the Lean proof for the polyominoes.
-/

namespace OMA.S_oeis_a007808_c2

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

/-- The height of `P` measured along the diagonal: the highest diagonal met by a column of `P`
(0 for the empty list). -/
def dheight (P : List (ℕ × ℕ)) : ℕ := (diagTops 0 P).foldr max 0

/-- A007808: the number of directed column-convex polyominoes of height `n`, the empty polyomino
being the only one of height 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {P : List (ℕ × ℕ) | (P = [] ∨ IsDCC P) ∧ dheight P = n}

/-- The recurrence of the entry's name and Plouffe's corrected conjectures, for the number of
directed column-convex polyominoes of height n. -/
theorem main :
    a 0 = 1 ∧ a 1 = 1 ∧
    (∀ k : ℕ, a (k + 1) = (k + 1) * a k + ∑ j ∈ Finset.Icc 1 k, a j) ∧
    (∀ n : ℕ, 1 ≤ n → round ((n.factorial : ℝ) * (n : ℝ) * (Real.exp 1 - 2)) = (a n : ℤ)) ∧
    (∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ => (a n : ℝ) / (n.factorial : ℝ) * x ^ n)
        (1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2)) := by
  sorry

end OMA.S_oeis_a007808_c2
