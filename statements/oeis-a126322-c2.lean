-- corrects: oeis-a126322
import Mathlib

/-!
# A126322: hex trees with no branches of length 1, their generating function and Mathar's recurrence

Source: https://oeis.org/A126322
Credit: completing edition by @pankajarm (former edition by @vivanpoddar, @dogaozden and @CydeWeys).

**The entry.** A126322 (offset 0), Number of hex trees with n edges and no branches of length 1;
data 1, 0, 9, 27, 90, 297, 1053, 3888, 14742, 56619, 219429, 857304, ... (Emeric Deutsch, Dec 25
2006). Comment: A hex tree is a rooted tree where each vertex has 0, 1, or 2 children and, when only
one child is present, it is either a left child, or a middle child, or a right child. Formula
section:
  a(n) = A126321(n,0).
  G.f.: (1-3z+9z^2)[1-3z-sqrt(1-6z+9z^2-36z^4)]/(18z^4).
  Conjecture: (n+4)*(25*n^2+230*n+1137)*a(n) +3*(-50*n^3-585*n^2-3169*n-4248) *a(n-1)
  +9*(25*n^3+255*n^2+932*n-1764) *a(n-2) +29484*a(n-3) -36*(n-4) *(25*n^2+280*n+1392) *a(n-4)=0.
  - R. J. Mathar, Jun 17 2016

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
length 1 of t (as in A126323). `a n` is the number of hex trees with n edges and `shortB t = 0`
(no branch of length 1): 1 for n = 0 (the one-vertex tree), 0 for n = 1, 9 for n = 2 (the paths;
the tree V has two branches of length 1). The theorem has two conjuncts: (i) with Q the power series
square root of 1 - 6x + 9x^2 - 36x^4 with constant term 1, 18 x^4 Sum_n a(n) x^n =
(1 - 3x + 9x^2) (1 - 3x - Q), the entry's g.f. with its denominator cleared; (ii) Mathar's
recurrence for the count, for every n >= 4, with the former edition's coefficients (expanded).

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 17963; proofs by @dogaozden,
PR 74028, and @CydeWeys, PR 90110) takes the g.f. as the definition, a(n) the coefficient of x^n of
the entry's series written with the square root of 1 - 6x + 9x^2 - 36x^4, and proves the recurrence
for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the count of
the entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's (Emeric Deutsch). For the coefficients of the g.f. (not
the count of trees) the recurrence is proved in Lean by the former edition and, from the same g.f.,
in an earlier public report (site issue 300114). No Lean proof that the number of hex trees with no
branch of length 1 has the entry's g.f. was found (GitHub code search for A126322 and for hex trees
in Lean, the site's issues and pull requests with their bodies, the public-repository lists). New
here is only the Lean proof that the count has the entry's g.f., and with it the recurrence for the
count.
-/

namespace OMA.S_oeis_a126322_c2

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

/-- The number of hex trees with n edges and no branches of length 1. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {t : HexTree | t.edges = n ∧ t.shortB = 0}

/-- The g.f. of the entry for the count (denominator cleared), and Mathar's recurrence for the
count for n >= 4. -/
theorem main :
    (∀ Q : ℚ⟦X⟧, Q ^ 2 = 1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4 → constantCoeff Q = 1 →
      18 * X ^ 4 * PowerSeries.mk (fun n => (a n : ℚ)) = (1 - 3 * X + 9 * X ^ 2) * (1 - 3 * X - Q)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (25 * (n : ℚ) ^ 3 + 330 * (n : ℚ) ^ 2 + 2057 * (n : ℚ) + 4548) * (a n : ℚ)
        + (-150 * (n : ℚ) ^ 3 - 1755 * (n : ℚ) ^ 2 - 9507 * (n : ℚ) - 12744) * (a (n - 1) : ℚ)
        + (225 * (n : ℚ) ^ 3 + 2295 * (n : ℚ) ^ 2 + 8388 * (n : ℚ) - 15876) * (a (n - 2) : ℚ)
        + (29484) * (a (n - 3) : ℚ)
        + (-900 * (n : ℚ) ^ 3 - 6480 * (n : ℚ) ^ 2 - 9792 * (n : ℚ) + 200448) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a126322_c2
