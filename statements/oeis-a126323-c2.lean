-- corrects: oeis-a126323
import Mathlib

/-!
# A126323: the branches of length 1 of all hex trees, their generating function and Mathar's recurrence

Source: https://oeis.org/A126323
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @Genbox).

**The entry.** A126323 (offset 0), Number of branches of length 1 in all hex trees with n edges;
data 0, 3, 2, 15, 80, 399, 1956, 9546, 46552, 227100, ... (Emeric Deutsch, Dec 25 2006). Comment: A
hex tree is a rooted tree where each vertex has 0, 1, or 2 children and, when only one child is
present, it is either a left child, or a middle child, or a right child. Formula section:
  a(n) = Sum_{k=0..n} k*A126321(n,k).
  G.f.: (1-3z)^2*[2-9z+5z^2-(2-3z)sqrt(1-6z+5z^2)]/[2z^2*sqrt(1-6z+5z^2)].
  Conjecture: -(n+2)*(1176*n^2+350135*n-2095015)*a(n) +3*(-392*n^3+1110577*n^2-6230546*n-1231580)*a(n-1)
  +(43512*n^3-9103273*n^2+68264245*n-103131090) *a(n-2) -15*(n-4)*(2744*n^2-398547*n+1917624)*a(n-3)=0.
  - R. J. Mathar, Jun 17 2016
Example (A126321): among the 10 hex trees with two edges only the tree V has 2 branches of length 1.

**What is stated.** A hex tree (`HexTree`) is a leaf, a root with one child that is its left,
middle or right child (`one d t`, d = 0, 1, 2 for the three positions) and the subtree t of that
child, or a root with two children (`two l r`, a left and a right child with their subtrees).
`edges` is the number of edges. A branch (J. Riordan, Enumeration of plane trees by branches and
endpoints, the notion of A126179 and A126321) is a maximal downward path whose interior vertices
have exactly one child: it starts with an edge leaving the root or leaving a vertex with two
children, goes on through vertices with one child and ends at a leaf or at a vertex with two
children; its length is its number of edges. So a branch of length 1 is a single edge leaving the
root or a vertex with two children whose lower end is a leaf or a vertex with two children.
`endInd t` is 1 when the root of t is a leaf or has two children, and 0 when it has one child;
`sIn t` counts the branches of length 1 inside t below its root when t hangs below another vertex
(that is, starting at vertices of t with two children), and `shortB t` counts the branches of
length 1 of t: those starting at its root (the edges from the root to children c with
`endInd c = 1`) and those inside its subtrees. `a n` is the sum of `shortB` over the (finitely
many) hex trees with n edges (3 for n = 1, the three one-edge trees; 2 for n = 2, from V). The
theorem has two conjuncts: (i) with Q the power series square root of 1 - 6x + 5x^2 with constant
term 1 (Q^2 = 1 - 6x + 5x^2), 2 x^2 Q Sum_n a(n) x^n = (1 - 3x)^2 (2 - 9x + 5x^2 - (2 - 3x) Q), the
entry's g.f. with its denominator cleared; (ii) Mathar's recurrence for the count, for every n >= 4,
with the former edition's coefficients (expanded; the former edition records that it fails at
n = 3).

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 17965; proof by @Genbox, PR
39432, with a later proof in PR 73260) takes the g.f. as the definition, a(n) the coefficient of x^n
of the entry's series written with the square root of 1 - 6x + 5x^2, and proves the recurrence for
its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the count of the
entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's (Emeric Deutsch). For the coefficients of the g.f. (not
the count of branches) the recurrence is proved in Lean by the former edition and, from the same
g.f., in the isitsolved report iis:2611.00226 (site issue 322827). No Lean proof that the number of
branches of length 1 of hex trees has the entry's g.f. was found (GitHub code search for A126323
and for hex trees in Lean, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f., and
with it the recurrence for the count.
-/

namespace OMA.S_oeis_a126323_c2

open PowerSeries

/-- A hex tree: a leaf, a root with one child in one of three positions (left, middle, right)
and the subtree of that child, or a root with a left and a right child and their subtrees. -/
inductive HexTree : Type
  | leaf : HexTree
  | one (d : Fin 3) (t : HexTree) : HexTree
  | two (l r : HexTree) : HexTree

namespace HexTree

/-- The number of edges. -/
def edges : HexTree → ℕ
  | leaf => 0
  | one _ t => edges t + 1
  | two l r => edges l + edges r + 2

/-- 1 when the root is a leaf or has two children (a branch ends there), 0 otherwise. -/
def endInd : HexTree → ℕ
  | leaf => 1
  | one _ _ => 0
  | two _ _ => 1

/-- The branches of length 1 starting at the vertices with two children. -/
def sIn : HexTree → ℕ
  | leaf => 0
  | one _ t => sIn t
  | two l r => endInd l + endInd r + sIn l + sIn r

/-- The number of branches of length 1. -/
def shortB : HexTree → ℕ
  | leaf => 0
  | one _ t => endInd t + sIn t
  | two l r => endInd l + endInd r + sIn l + sIn r

end HexTree

/-- The number of branches of length 1 in all hex trees with n edges. -/
noncomputable def a (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : HexTree | t.edges = n}, t.shortB

/-- The g.f. of the entry for the count (denominator cleared), and Mathar's recurrence for the
count for n >= 4. -/
theorem main :
    (∀ Q : ℚ⟦X⟧, Q ^ 2 = 1 - 6 * X + 5 * X ^ 2 → constantCoeff Q = 1 →
      2 * X ^ 2 * Q * PowerSeries.mk (fun n => (a n : ℚ)) =
        (1 - 3 * X) ^ 2 * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (-1176 * (n : ℚ) ^ 3 - 352487 * (n : ℚ) ^ 2 + 1394745 * (n : ℚ) + 4190030) * (a n : ℚ)
        + (-1176 * (n : ℚ) ^ 3 + 3331731 * (n : ℚ) ^ 2 - 18691638 * (n : ℚ) - 3694740) * (a (n - 1) : ℚ)
        + (43512 * (n : ℚ) ^ 3 - 9103273 * (n : ℚ) ^ 2 + 68264245 * (n : ℚ) - 103131090) * (a (n - 2) : ℚ)
        + (-41160 * (n : ℚ) ^ 3 + 6142845 * (n : ℚ) ^ 2 - 52677180 * (n : ℚ) + 115057440) * (a (n - 3) : ℚ)
        = 0) := by
  sorry

end OMA.S_oeis_a126323_c2
