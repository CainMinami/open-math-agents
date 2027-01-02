-- corrects: oeis-a061639
import Mathlib

/-!
# A061639: planted plane trees with every 2-valent node isolated, their g.f. and Mathar's recurrence

Source: https://oeis.org/A061639
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @romechenko).

**The entry.** A061639 (offset 0), Number of planar planted trees with n non-root nodes and every
2-valent node isolated. Comment: Isolated 2-valent node is a 2-valent node non-adjacent to any
other 2-valent node. Data 0, 1, 1, 1, 4, 10, 28, 85, 262, 829, 2677, 8776, ... (Vladeta Jovovic,
Jun 13 2001; Goulden and Jackson, Combinatorial Enumeration, Problem 2.7.4). Formula section:
  G.f.: (1+x+x^2-sqrt(1-2x-5x^2-6x^3-3x^4))/(2*(1+x+x^2)). - Paul Barry, Mar 07 2010
  Conjecture: n*a(n) +2*(2-n)*a(n-1) +(14-5*n)*a(n-2) +6*(3-n)*a(n-3) +3*(4-n)*a(n-4)=0.
  - R. J. Mathar, Nov 15 2011

**What is stated.** A plane tree is a root with an ordered list of subtrees (`OTree.node`); its
edges are one edge from each vertex to each of its children, and the outdegree of a vertex is its
number of children. A planar planted tree is a plane tree whose root has exactly one child,
`node [s]`; its non-root nodes are in bijection with its edges (each non-root node with the edge
to its parent), so "n non-root nodes" is `edges = n`. The degree of the root of a planted tree is
1, and a non-root node has degree (number of children) + 1, so the 2-valent nodes are the non-root
nodes with exactly one child, that is the vertices of `s` of outdegree 1. Two 2-valent nodes are
adjacent exactly when one is the only child of the other, so every 2-valent node is isolated iff no
vertex of `s` has exactly one child which itself has exactly one child (`s.Every NoOneOne`).
`a n` is the number of such planted trees with n non-root nodes (a finite set; `Set.ncard`;
`a 0 = 0`, as there is no planted tree without a non-root node). With R and S the radicand and
its power series square root of constant term 1 as in the former edition, the theorem has two
conjuncts: (i) for every n, a(n) is the coefficient of x^n in the entry's g.f.
(1 + x + x^2 - S)/(2 + 2x + 2x^2); (ii) Mathar's recurrence for the count for every n >= 4 (it
involves a(n-4) and the offset is 0), with the former edition's coefficients.

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 18164; proof by
@romechenko, PR 47504, shortened in PRs 56567, 130619 and 385491) takes the g.f. as the definition
of a(n) and proves the recurrence for its coefficients. This edition keeps that recurrence
(conjunct (ii)), states it for the count of the entry's name, and adds (i), which links the count
with the g.f.

**Earlier work.** The count and its g.f. are from Goulden and Jackson's book (the entry's
reference; the closed form is Paul Barry's); Peter Bala noted in the entry (May 30 2017) that the
g.f. satisfies a first-order differential equation from which Mathar's recurrence follows. For the
coefficients of the g.f. (not the tree count) the recurrence is proved in Lean by the former
edition. No Lean proof that the count of these planted trees has the entry's g.f. was found
(GitHub code search for A061639 and for planted trees in Lean, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the tree count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a061639_c2

open PowerSeries

/-- A plane (ordered) tree: a root with an ordered list of subtrees. -/
inductive OTree : Type
  | node : List OTree → OTree

namespace OTree

mutual
/-- The number of edges of a plane tree. -/
def edges : OTree → ℕ
  | node c => fEdges c
/-- The number of edges of the tree whose root has the subtrees `l`: one edge from the root to
each of them, plus their own edges. -/
def fEdges : List OTree → ℕ
  | [] => 0
  | t :: l => edges t + 1 + fEdges l
end

/-- The outdegree of the root: its number of children. -/
def outdeg : OTree → ℕ
  | node c => c.length

mutual
/-- Every vertex of the tree has a list of children satisfying `P`. -/
def Every (P : List OTree → Prop) : OTree → Prop
  | node c => P c ∧ FEvery P c
/-- Every vertex of every tree of the list has a list of children satisfying `P`. -/
def FEvery (P : List OTree → Prop) : List OTree → Prop
  | [] => True
  | t :: l => Every P t ∧ FEvery P l
end

end OTree

/-- A vertex with children `c` does not have exactly one child which itself has exactly one child. -/
def NoOneOne (c : List OTree) : Prop := ¬ (c.length = 1 ∧ ∀ t ∈ c, t.outdeg = 1)

/-- A061639: the number of planar planted trees `node [s]` with n non-root nodes in which every
2-valent node is isolated. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : OTree | t.edges = n ∧ ∃ s : OTree, t = OTree.node [s] ∧ s.Every NoOneOne}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 5 * X ^ 2 - 6 * X ^ 3 - 3 * X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The g.f. of the entry for the count, and Mathar's recurrence for the count. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n ((1 + X + X ^ 2 - S) * (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * (a n : ℚ) + (-2 * (n : ℚ) + 4) * (a (n - 1) : ℚ) + (-5 * (n : ℚ) + 14) * (a (n - 2) : ℚ)
        + (-6 * (n : ℚ) + 18) * (a (n - 3) : ℚ) + (-3 * (n : ℚ) + 12) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a061639_c2
