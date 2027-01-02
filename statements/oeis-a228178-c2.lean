-- corrects: oeis-a228178
import Mathlib

/-!
# A228178: the boundary edges of all ordered trees, their generating function and Mathar's recurrence

Source: https://oeis.org/A228178
Credit: completing edition by @pankajarm (former edition by @ivillar and @Salofe).

**The entry.** A228178 (offset 0), The number of boundary edges for all ordered trees with n
edges; data 1, 4, 14, 47, 157, 529, 1805, 6238, 21812, 77062, 274738, 987276, ... (Louis Shapiro,
Aug 20 2013). Formula section:
  G.f.: (x*C+2*x^2*C^4)/(1-x) where C is the g.f. for the Catalan numbers A000108.
  Conjecture: 2*(n+3)*a(n) +2*(-7*n-11)*a(n-1) +(29*n+7)*a(n-2) +(-21*n+19)*a(n-3) +2*(2*n-5)*a(n-4)=0.
  - R. J. Mathar, Aug 25 2013
Example: The 5 ordered trees with 3 edges have 3,3,2,3,3 boundary edges with UDUDUD having but 2.

**What is stated.** An ordered tree is a root with an ordered list of subtrees (`OTree.node`); its
edges are one edge from each vertex to each of its children. Its boundary edges are the edges of
its leftmost path (from the root, always to the first child, down to a leaf; `leftLen` edges) and
of its rightmost path (always to the last child; `rightLen` edges). The two paths share their
edges down to the first vertex with two or more children, and no edge after it, so the number of
boundary edges `boundary` is 0 for the one-vertex tree, 1 + (that of the subtree) when the root has
one child, and (1 + leftLen of the first subtree) + (1 + rightLen of the last subtree) when the
root has two or more children (3, 3, 2, 3, 3 for the trees with 3 edges, as in the entry's
example). `bnd n` is the sum of `boundary` over the (finitely many) ordered trees with n edges.
The g.f. of the entry has no constant term, x + 4x^2 + 14x^3 + ..., and is the g.f. of `bnd` (the
coefficient of x^m is the total for the trees with m edges), while the data are listed with offset
0: the entry's a(k) is `bnd (k + 1)`, the total for the trees with k + 1 edges (a(0) = 1 for the
one tree with one edge, a(2) = 14 = 3 + 3 + 2 + 3 + 3). The theorem has two conjuncts:
(i) with T the Catalan series (the power series with T = 1 + x T^2, which has exactly one
solution), (1 - x) Sum_m bnd(m) x^m = x T + 2 x^2 T^4, the entry's g.f. with its denominator
cleared, as in the former edition; (ii) Mathar's recurrence in the indexing of the entry and its
data, a(k) = bnd (k + 1), for every n >= 4 (it involves a(n-4)), with the former edition's
coefficients.

**Earlier edition.** The former edition (statement by @ivillar, PR 29916; proof by @Salofe, PR
30932, with later proofs in PRs 34780, 65617 and 221942) takes the g.f. as the definition and
proves the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)),
states it for the count of the entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's (Louis Shapiro). For the coefficients of the g.f. (not
the boundary-edge count) the recurrence is proved in Lean by the former edition. No Lean proof
that the total of the boundary edges of ordered trees has the entry's g.f. was found (GitHub code
search for A228178 and for ordered trees and boundary edges in Lean, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a228178_c2

open PowerSeries

/-- An ordered (plane) tree: a root with an ordered list of subtrees. -/
inductive OTree : Type
  | node : List OTree → OTree

namespace OTree

mutual
/-- The number of edges of an ordered tree. -/
def edges : OTree → ℕ
  | node c => fEdges c
/-- The number of edges of the tree whose root has the subtrees `l`: one edge from the root to
each of them, plus their own edges. -/
def fEdges : List OTree → ℕ
  | [] => 0
  | t :: l => edges t + 1 + fEdges l
end

mutual
/-- The number of edges of the leftmost path from the root. -/
def leftLen : OTree → ℕ
  | node c => fLeft c
/-- The number of edges of the leftmost path from a root with the subtrees `l`. -/
def fLeft : List OTree → ℕ
  | [] => 0
  | t :: _ => leftLen t + 1
end

mutual
/-- The number of edges of the rightmost path from the root. -/
def rightLen : OTree → ℕ
  | node c => fRight c
/-- The number of edges of the rightmost path from a root with the subtrees `l`. -/
def fRight : List OTree → ℕ
  | [] => 0
  | [t] => rightLen t + 1
  | _ :: u :: l => fRight (u :: l)
end

/-- The number of boundary edges: the edges of the leftmost or of the rightmost path. -/
def boundary : OTree → ℕ
  | node [] => 0
  | node [t] => boundary t + 1
  | node (t :: u :: l) => fLeft (t :: u :: l) + fRight (t :: u :: l)

end OTree

/-- The number of boundary edges for all ordered trees with n edges. -/
noncomputable def bnd (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : OTree | t.edges = n}, t.boundary

/-- The g.f. of the entry for the count (denominator cleared), and Mathar's recurrence for the
count in the indexing of the entry, a(k) = bnd (k + 1). -/
theorem main :
    (∀ T : ℚ⟦X⟧, T = 1 + X * T ^ 2 →
      PowerSeries.mk (fun n => (bnd n : ℚ)) * (1 - X) = X * T + 2 * X ^ 2 * T ^ 4) ∧
    (∀ n : ℕ, 4 ≤ n →
      2 * ((n : ℚ) + 3) * (bnd (n + 1) : ℚ) + 2 * (-7 * (n : ℚ) - 11) * (bnd n : ℚ) +
        (29 * (n : ℚ) + 7) * (bnd (n - 1) : ℚ) + (-21 * (n : ℚ) + 19) * (bnd (n - 2) : ℚ) +
        2 * (2 * (n : ℚ) - 5) * (bnd (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a228178_c2
