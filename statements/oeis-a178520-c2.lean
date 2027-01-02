-- corrects: oeis-a178520
import Mathlib

/-!
# A178520: the generating function and Mathar's recurrence for ordered trees with no cherry

Source: https://oeis.org/A178520
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A178520 (offset 0), Number of ordered trees with n edges and with no vertex of
outdegree 2 that have two leaves as their two children; data 1, 1, 1, 4, 11, 32, 98, 309, 998,
3285, 10981, 37178, ... (Emeric Deutsch, May 31 2010). Formula section:
  G.f.: G=G(z) satisfies (G+z^2)*(1-z*G)=1.
  Conjecture D-finite with recurrence: (n+1)*a(n) +(n+2)*a(n-1) +(n+9)*a(n-2) +(-82*n+203)*a(n-3)
  +5*(2*n-9)*a(n-4) +21*(2*n-11)*a(n-5) +(n-8)*a(n-6) +5*(n-9)*a(n-7) +21*(n-10)*a(n-8)=0.
  - R. J. Mathar, Jan 28 2020
Example: a(3)=4 because among the 5 ordered trees with 3 edges only -< has a forbidden vertex
(the root).

**What is stated.** An ordered (plane) tree is a root with an ordered list of subtrees
(`OTree.node`); its edges are one edge from each vertex to each of its children. A leaf is a
vertex with no children. `NoCherry c` says that a vertex whose children are the list `c` is not
a vertex of outdegree 2 whose two children are both leaves, and `Every NoCherry t` says this of
every vertex of `t`. `a n` is the number of ordered trees with n edges all of whose vertices
satisfy it (a finite set; the count is `Set.ncard`). The theorem has two conjuncts:
(i) the g.f. of the count, G = Sum_n a(n) x^n, satisfies the entry's equation
(G + x^2)(1 - x G) = 1 (which has exactly one power series solution);
(ii) Mathar's recurrence for the count for every n >= 8 (it involves a(n-8) and the offset is
0), the former edition's coefficients word for word, over the rationals.

**Earlier edition.** The former edition (statement by @ivillar, PR 17631; proof by @ivillar,
PR 48946, shortened by @Cameron-Lyons, PRs 150617 and 174340) takes the power series solution of
the g.f. equation as the definition of a(n) and proves the recurrence for its coefficients. This
edition keeps that recurrence (conjunct (ii)), states it for the count of the entry's name, and
adds (i), which links the count with the g.f.

**Earlier work.** The g.f. equation is the entry's formula (Emeric Deutsch). For the
coefficients of the g.f. (not the tree count), the recurrence is proved in Lean by the former
edition, and its faithfulness was confirmed in site review issue 332657 (@luca-derosa-icarus).
In Lean, google-deepmind/formal-papers (PaperLib/Combinatorics/Enumerative/TreeLukasiewicz/
Series.lean) identifies outdegree-weighted sums over ordered trees with an implicit tree series;
the restriction here depends on the children of a vertex being leaves, not on outdegrees alone,
so that theorem does not give this count. No Lean proof that the count of these trees has the
entry's g.f. was found (GitHub code search for A178520 and for ordered trees in Lean, the site's
issues and pull requests with their bodies, the public-repository lists). New here is only the
Lean proof that the tree count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a178520_c2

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

/-- A leaf: a vertex with no children. -/
def IsLeaf : OTree → Prop
  | node c => c = []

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

/-- A vertex with children `c` is not a vertex of outdegree 2 whose two children are leaves. -/
def NoCherry (c : List OTree) : Prop := ¬ (c.length = 2 ∧ ∀ t ∈ c, t.IsLeaf)

/-- A178520: the number of ordered trees with n edges and with no vertex of outdegree 2 that has
two leaves as its two children. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {t : OTree | t.edges = n ∧ t.Every NoCherry}

/-- The g.f. equation of the entry for the count, and Mathar's recurrence for the count. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) + X ^ 2) * (1 - X * PowerSeries.mk (fun n => (a n : ℚ))) = 1 ∧
    (∀ n : ℕ, 8 ≤ n →
      (1 + (n : ℚ)) * (a n : ℚ) + (2 + (n : ℚ)) * (a (n - 1) : ℚ) +
        (9 + (n : ℚ)) * (a (n - 2) : ℚ) + (203 - 82 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (-45 + 10 * (n : ℚ)) * (a (n - 4) : ℚ) + (-231 + 42 * (n : ℚ)) * (a (n - 5) : ℚ) +
        (-8 + (n : ℚ)) * (a (n - 6) : ℚ) + (-45 + 5 * (n : ℚ)) * (a (n - 7) : ℚ) +
        (-210 + 21 * (n : ℚ)) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a178520_c2
