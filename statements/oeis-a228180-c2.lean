-- corrects: oeis-a228180
import Mathlib

/-!
# A228180: the single edges on the boundary of ordered trees, their generating function and Mathar's recurrence

Source: https://oeis.org/A228180
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A228180 (offset 0), The number of single edges on the boundary of ordered trees
with n edges; data 0, 1, 2, 6, 19, 61, 199, 661, 2234, 7668, 26674, ... (Louis Shapiro, Aug 20
2013). Formula section:
  G.f.: (x*C+2*x^3*C^4)/(1-x) where C is the g.f. for the Catalan numbers A000108.
  Conjecture: 2*(n+1)*a(n) +(-13*n+5)*a(n-1) +(23*n-37)*a(n-2) +6*(-2*n+5)*a(n-3)=0.
  - R. J. Mathar, Aug 25 2013
Example: For n=3 the UUUDDD has 3 single edges while UUDDUD, UDUUDD and UUDUDD each have one
single edge, i.e., an edge with no siblings.

**What is stated.** An ordered tree is a root with an ordered list of subtrees (`OTree.node`); its
edges are one edge from each vertex to each of its children. A single edge is an edge from a
vertex with exactly one child (an edge with no siblings, as in the entry's example). The boundary
edges are the edges of the leftmost path (from the root, always to the first child, down to a
leaf) and of the rightmost path (always to the last child). `sLeft t` and `sRight t` count the
single edges of the leftmost and of the rightmost path of t; `lastR l` is `sRight` of the last
tree of the list l (0 for the empty list). The two paths share their edges down to the first
vertex with two or more children, whose own edges are not single, and no edge after it, so the
number `single t` of single boundary edges is 0 for the one-vertex tree, 1 + (that of the
subtree) when the root has one child, and (sLeft of the first subtree) + (sRight of the last
subtree) when the root has two or more children (3, 0, 1, 1, 1 for the trees with 3 edges, as in
the entry's example). `sb n` is the sum of `single` over the (finitely many) ordered trees with n
edges, the count of the entry's name. The theorem has two conjuncts: (i) with T the Catalan series
(the power series with T = 1 + x T^2, which has exactly one solution),
(1 - x) Sum_n sb(n) x^n = x T + 2 x^3 T^4, the entry's g.f. with its denominator cleared; (ii)
Mathar's recurrence for the count, for every n >= 4, with the former edition's coefficients (the
recurrence fails at n = 3, where the left side is 12, as the former edition records).

**Earlier edition.** The former edition (statement by @ivillar, PR 26303; proof by @ivillar, PR
30140, shortened in PR 72396 and later) takes the g.f. as the definition, a(n) the coefficient of
x^n of the entry's series written with the square root of 1 - 4x, and proves the corrected
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's (Louis Shapiro; see also Davenport, Pudwell, Shapiro and
Woodson, The Boundary of Ordered Trees, J. Integer Sequences 18 (2015), Article 15.5.8). For the
coefficients of the g.f. (not the count) the recurrence is proved in Lean by the former edition. No
Lean proof that the count of single boundary edges of ordered trees has the entry's g.f. was found
(GitHub code search for A228180 and for ordered trees and boundary edges in Lean, the site's issues
and pull requests with their bodies, the public-repository lists). New here is only the Lean proof
that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a228180_c2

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

/-- The number of single edges (edges with no siblings) of the leftmost path from the root. -/
def sLeft : OTree → ℕ
  | node [] => 0
  | node [t] => sLeft t + 1
  | node (t :: _ :: _) => sLeft t

mutual
/-- The number of single edges of the rightmost path from the root. -/
def sRight : OTree → ℕ
  | node [] => 0
  | node [t] => sRight t + 1
  | node (_ :: u :: l) => lastR (u :: l)
/-- `sRight` of the last tree of a list (0 for the empty list). -/
def lastR : List OTree → ℕ
  | [] => 0
  | [t] => sRight t
  | _ :: u :: l => lastR (u :: l)
end

/-- The number of single edges on the boundary (the leftmost and the rightmost path). -/
def single : OTree → ℕ
  | node [] => 0
  | node [t] => single t + 1
  | node (t :: u :: l) => sLeft t + lastR (u :: l)

end OTree

/-- The number of single edges on the boundary of all ordered trees with n edges. -/
noncomputable def sb (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : OTree | t.edges = n}, t.single

/-- The g.f. of the entry for the count (denominator cleared), and Mathar's recurrence for the
count for n >= 4. -/
theorem main :
    (∀ T : ℚ⟦X⟧, T = 1 + X * T ^ 2 →
      PowerSeries.mk (fun n => (sb n : ℚ)) * (1 - X) = X * T + 2 * X ^ 3 * T ^ 4) ∧
    (∀ n : ℕ, 4 ≤ n →
      (2 * (n : ℚ) + 2) * (sb n : ℚ) + (-13 * (n : ℚ) + 5) * (sb (n - 1) : ℚ) +
        (23 * (n : ℚ) - 37) * (sb (n - 2) : ℚ) + (-12 * (n : ℚ) + 30) * (sb (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a228180_c2
