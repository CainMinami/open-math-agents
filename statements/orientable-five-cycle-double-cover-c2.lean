-- corrects: orientable-five-cycle-double-cover
import Mathlib

/-!
# Orientable 5-cycle double cover conjecture (Archdeacon, Jaeger)

Source: arXiv:2607.16356, Section 9.3, Conjecture 21: "Every bridgeless graph admits an orientable
5-cycle double cover." The same section defines it: "An orientable cycle double cover of a graph G
is a list of Eulerian subgraphs, each equipped with a directed Eulerian orientation, such that every
edge of G is used exactly once in each direction. An orientable k-cycle double cover of a graph G is
an orientable cycle double cover with at most k Eulerian subgraphs."

**What was wrong.** The tail and the head were asked for every element of the type of edges, also
for those that are not edges of the graph. For a graph without vertices whose edge type is not empty
there is no such function, and the earlier statement was refuted by this.

**What changed.** The subgraphs, the tails and the heads are given only on the edges of the graph.
For a graph without edges there is then nothing to give. Nothing else is changed.

Notes.
* The paper says "We allow parallel edges and loops in graphs", so the statement uses Mathlib's
  multigraph `Graph α β`, with finitely many vertices and edges.
* Bridgeless: no set S of vertices has exactly one edge with one end in S and the other end outside
  S. An edge is a bridge exactly when it alone forms such a cut.
* The list of at most five Eulerian subgraphs is given by five sets of edges, where empty sets fill
  up the list. Eulerian and oriented means: at every vertex the number of edges going out is the
  number of edges coming in. The subgraphs need not be connected, as usual for even subgraphs.
* Every edge is in exactly two of the five sets, and these two use it in opposite directions. A loop
  has the same tail and head and is in two sets like the other edges.
-/

namespace OMA.S_orientable_five_cycle_double_cover_c2

/-- **Orientable 5-cycle double cover conjecture.** Every finite bridgeless graph has five oriented
Eulerian subgraphs that use every edge exactly once in each direction. -/
theorem main : ∀ (α β : Type*) (G : Graph α β),
    G.vertexSet.Finite → G.edgeSet.Finite →
    (∀ S : Set α,
      {e | e ∈ G.edgeSet ∧ ∃ x y, G.IsLink e x y ∧ x ∈ S ∧ y ∉ S}.ncard ≠ 1) →
    ∃ (C : Fin 5 → Set ↥G.edgeSet) (tail head : Fin 5 → ↥G.edgeSet → α),
      (∀ i, ∀ e ∈ C i, G.IsLink (e : β) (tail i e) (head i e)) ∧
      (∀ i, ∀ x : α,
        {e | e ∈ C i ∧ tail i e = x}.ncard = {e | e ∈ C i ∧ head i e = x}.ncard) ∧
      (∀ e : ↥G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2) ∧
      (∀ e : ↥G.edgeSet, ∀ i j, i ≠ j → e ∈ C i → e ∈ C j →
        tail i e = head j e ∧ head i e = tail j e) := by
  sorry

end OMA.S_orientable_five_cycle_double_cover_c2
