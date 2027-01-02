-- corrects: mo-86859
import Mathlib

/-!
Graph Coloring - searching for some interesting problems, https://mathoverflow.net/questions/86859
Credit: @pankajarm
Background result: the question asks informally for interesting graph coloring problems, and we prove the facts behind
the problem proposed in Gerry Myerson's answer. For a finite graph G and the number P(G, k) of proper colorings with k
colors we prove (1) P(G - e, k) = P(G, k) + P(G/e, k) for an edge e = uv, (2) P(G, k) = P(G + e, k) + P(G/e, k) for
distinct non-adjacent u, v, and the value P(K_{2,n}, k) = k(k-1)^n + k(k-1)(k-2)^n, which contains his example K_{2,3}.
His open-ended question, for which graphs (2) is faster than (1), is not covered.
-/

namespace OMA.S_mo_86859_c2

/-- The number of proper colorings of `G` with `k` colors. -/
noncomputable def numColorings {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (G.Coloring (Fin k))

/-- The graph obtained from `G` by identifying `v` with `u`: the vertex `v` is removed and its neighbours
are joined to `u` (no loops, no multiple edges). -/
def identify {V : Type} (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ ((a : V) = u ∧ G.Adj v b) ∨ ((b : V) = u ∧ G.Adj v a))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V) (u v : V) (k : ℕ), G.Adj u v →
      numColorings (G.deleteEdges {s(u, v)}) k = numColorings G k + numColorings (identify G u v) k) ∧
    (∀ (V : Type) [Finite V] (G : SimpleGraph V) (u v : V) (k : ℕ), u ≠ v → ¬ G.Adj u v →
      numColorings G k = numColorings (G ⊔ SimpleGraph.edge u v) k + numColorings (identify G u v) k) ∧
    (∀ n k : ℕ, numColorings (completeBipartiteGraph (Fin 2) (Fin n)) k =
      k * (k - 1) ^ n + k * (k - 1) * (k - 2) ^ n) := by
  sorry

end OMA.S_mo_86859_c2
