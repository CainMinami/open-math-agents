-- corrects: arxiv-2212.12764
import Mathlib

/-!
# The small quasi-kernel conjecture

Source: https://arxiv.org/abs/2212.12764 (version 1), abstract: "A quasi-kernel Q ⊆ V(D) is an
independent set in D such that every vertex in V(D) can be reached in at most two steps from a
vertex in Q. It is an open problem whether every source-free directed graph has a quasi-kernel of
size at most |V(D)|/2, a problem known as the small quasi-kernel conjecture (SQKC)."

**What was wrong.** The statement was the Banach fixed-point theorem, which has nothing to do with
the source.

**What changed.** The small quasi-kernel conjecture is stated.

Notes.
* A digraph on a finite set V is a relation without loops; arcs in both directions between two
  vertices are allowed, as in the source. The arc u → v is `A u v`.
* Source-free means that every vertex has an ingoing arc. The word "at least" in the definition of a
  source in the abstract is a slip for "no".
* "In at most two steps" includes zero steps, for the vertices of Q.
* The source proves the conjecture from an unproved axiom (its Axiom 4, also stated as Conjecture
  12), so the conjecture stays open there.
* This is a well-known problem of 1976. In November 2026 the best bound for n vertices was still n −
  c n^{3/4} (arXiv:2611.22881). Disjoint unions of directed 4-cycles show that |V|/2 is best
  possible.
-/

namespace OMA.S_arxiv_2212_12764_c2

/-- Q is a quasi-kernel of the digraph A: no arc joins two vertices of Q, and every vertex is
reached from a vertex of Q in at most two steps. -/
def IsQuasiKernel {V : Type} (A : V → V → Prop) (Q : Finset V) : Prop :=
  (∀ u ∈ Q, ∀ v ∈ Q, ¬ A u v) ∧
    ∀ v, v ∈ Q ∨ (∃ q ∈ Q, A q v) ∨ ∃ q ∈ Q, ∃ u, A q u ∧ A u v

/-- **Small quasi-kernel conjecture.** Every finite digraph in which each vertex has an ingoing arc
has a quasi-kernel with at most half of the vertices. -/
theorem main : ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V := by
  sorry

end OMA.S_arxiv_2212_12764_c2
