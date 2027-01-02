-- corrects: oeis-a126180
import Mathlib

/-!
# A126180: the branches of all hex trees, their generating function and Mathar's recurrence

Source: https://oeis.org/A126180
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @marcusbuffett).

**The entry.** A126180 (offset 1), Number of branches in all hex trees with n edges (n>=1); data
3, 11, 48, 224, 1071, 5169, 25053, 121711, 592233, ... (Emeric Deutsch, Dec 19 2006). Comment: A hex
tree is a rooted tree where each vertex has 0, 1, or 2 children and, when only one child is
present, it is either a left child, or a median child, or a right child. Formula section:
  a(n) = Sum_{k=1..n} k*A126179(n,k).
  G.f.: (1-3z)[2-9z+5z^2-(2-3z)sqrt(1-6z+5z^2)]/[2z^2*sqrt(1-6z+5z^2)].
  Conjecture: -2*(n+2)*(239*n-1252)*a(n) +21*(220*n^2-997*n-578)*a(n-1)
  +(-12902*n^2+76676*n-77157)*a(n-2) +15*(n-3)*(584*n-2237)*a(n-3)=0. - R. J. Mathar, Jun 17 2016
Example: a(2)=11 because there are 3^2=9 path-trees of length 2 (each has 1 branch) and one
V-shaped tree having 2 branches.

**What is stated.** A hex tree (`HexTree`) is a leaf, a root with one child that is its left,
median or right child (`one d t`, d = 0, 1, 2 for the three positions) and the subtree t of that
child, or a root with two children (`two l r`, a left and a right child with their subtrees).
`edges` is the number of edges. A branch (J. Riordan, Enumeration of plane trees by branches and
endpoints, the notion of A126179) is a maximal downward path whose interior vertices have exactly
one child: it starts with an edge leaving the root or leaving a vertex with two children, goes on
through vertices with one child and ends at a leaf or at a vertex with two children. So the edges
of a hex tree split into its branches, one for each edge leaving the root or a vertex with two
children. `binCount t` is the number of vertices of t with two children, and the number of
branches `branches t` is 0 for a leaf, 1 + 2 * (binCount t) for `one d t` and
2 + 2 * (binCount l) + 2 * (binCount r) for `two l r` (9 trees with 1 branch and the V-shaped tree
with 2 branches for n = 2, as in the entry's example). `a n` is the sum of `branches` over the
(finitely many) hex trees with n edges. The g.f. of the entry is Sum_n a(n) z^n (the entry's offset
is 1; a(0) = 0 for the one-vertex tree, which is where the series starts). The theorem has two
conjuncts: (i) with T the g.f. of the hex trees (the power series with T = 1 + 3x T + x^2 T^2, which
has exactly one solution) and Q the power series square root of 1 - 6x + 5x^2 with constant term 1
(Q^2 = 1 - 6x + 5x^2; then Q = 1 - 3x - 2x^2 T),
2 x^2 Q Sum_n a(n) x^n = (1 - 3x) (2 - 9x + 5x^2 - (2 - 3x) Q), the entry's g.f. with its
denominator cleared; (ii) Mathar's recurrence for the count, for every n >= 4, with the former
edition's coefficients (expanded).

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 17962; proof by
@marcusbuffett, PR 72085, later shortened) takes the g.f. as the definition, a(n) the coefficient
of x^n of the entry's series written with the square root of 1 - 6x + 5x^2, and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's (Emeric Deutsch). For the coefficients of the g.f. (not
the count of branches) the recurrence is proved in Lean by the former edition and, from the same
g.f., in the isitsolved report iis:2611.00226 (site issue 293684). No Lean proof that the total
number of branches of hex trees has the entry's g.f. was found (GitHub code search for A126180 and
for hex trees in Lean, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f., and
with it the recurrence for the count.
-/

namespace OMA.S_oeis_a126180_c2

open PowerSeries

/-- A hex tree: a leaf, a root with one child in one of three positions (left, median, right)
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

/-- The number of vertices with two children. -/
def binCount : HexTree → ℕ
  | leaf => 0
  | one _ t => binCount t
  | two l r => binCount l + binCount r + 1

/-- The number of branches: one for each edge leaving the root or a vertex with two children. -/
def branches : HexTree → ℕ
  | leaf => 0
  | one _ t => 1 + 2 * binCount t
  | two l r => 2 + 2 * binCount l + 2 * binCount r

end HexTree

/-- The number of branches in all hex trees with n edges. -/
noncomputable def a (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : HexTree | t.edges = n}, t.branches

/-- The g.f. of the entry for the count (denominator cleared), and Mathar's recurrence for the
count for n >= 4. -/
theorem main :
    (∀ T Q : ℚ⟦X⟧, T = 1 + 3 * X * T + X ^ 2 * T ^ 2 → Q ^ 2 = 1 - 6 * X + 5 * X ^ 2 →
      constantCoeff Q = 1 →
      2 * X ^ 2 * Q * PowerSeries.mk (fun n => (a n : ℚ)) =
        (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (-478 * (n : ℚ) ^ 2 + 1548 * (n : ℚ) + 5008) * (a n : ℚ)
        + (4620 * (n : ℚ) ^ 2 - 20937 * (n : ℚ) - 12138) * (a (n - 1) : ℚ)
        + (-12902 * (n : ℚ) ^ 2 + 76676 * (n : ℚ) - 77157) * (a (n - 2) : ℚ)
        + (8760 * (n : ℚ) ^ 2 - 59835 * (n : ℚ) + 100665) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a126180_c2
