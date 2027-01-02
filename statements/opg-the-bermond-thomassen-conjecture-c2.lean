-- corrects: opg-the-bermond-thomassen-conjecture
import Mathlib

/-!
# The Bermond–Thomassen conjecture

Source: Open Problem Garden, "The Bermond-Thomassen Conjecture"; J.-C. Bermond and C. Thomassen,
Cycles in digraphs - a survey, J. Graph Theory 5 (1981). Conjecture: for every positive integer k,
every digraph with minimum out-degree at least 2k - 1 contains k disjoint cycles. The newest paper
on it, arXiv:2612.36586v1, Conjecture 1.1, says the same: "For every positive integer k, we have
f(k) = 2k - 1", where f(k) is the least d such that every digraph G with minimum out-degree at least
d has k disjoint cycles.

**What was wrong.** The vertex type could be empty. In the digraph without vertices every vertex has
out-degree at least 2k - 1, but there is no cycle, and the earlier statement was refuted by this.

**What changed.** The digraph has at least one vertex. arXiv:2612.36586 says it in the definition:
"For a nonempty digraph G, let δ⁺(G) denote its minimum out-degree". Nothing else is changed.

Notes.
* Digraphs are finite, without loops and without parallel arcs. Two opposite arcs are allowed, and
  they form a cycle of length 2, as in the source's extremal example, the symmetric complete digraph
  on 2k - 1 vertices.
* A cycle of length m is given by m ≥ 2 distinct vertices with an arc from each to the next,
  cyclically. Disjoint means without a common vertex.
* Status: known for k ≤ 3 and, by arXiv:2612.36586 (December 2026), for k ≥ 10^9000. All the values
  of k between are open, so the statement for every k is open.
-/

namespace OMA.S_opg_the_bermond_thomassen_conjecture_c2

/-- `c : Fin m → V` is a directed cycle of `G`: `m ≥ 2` distinct vertices with an arc from each to
the next one, cyclically (`finRotate m` sends `i` to `i + 1` modulo `m`). -/
def IsDirectedCycle {V : Type*} (G : Digraph V) {m : ℕ} (c : Fin m → V) : Prop :=
  2 ≤ m ∧ Function.Injective c ∧ ∀ i, G.Adj (c i) (c (finRotate m i))

/-- **Bermond–Thomassen conjecture.** For every `k ≥ 1`, every finite nonempty loopless digraph
with minimum out-degree at least `2k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem main : ∀ (k : ℕ), 0 < k → ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
    (∀ v, ¬ G.Adj v v) → (∀ v, 2 * k - 1 ≤ {w | G.Adj v w}.ncard) →
      ∃ (m : Fin k → ℕ) (c : (i : Fin k) → Fin (m i) → V),
        (∀ i, IsDirectedCycle G (c i)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)) := by
  sorry

end OMA.S_opg_the_bermond_thomassen_conjecture_c2
