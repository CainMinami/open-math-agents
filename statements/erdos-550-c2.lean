-- corrects: erdos-550
import Mathlib

/-!
Erdős Problem 550, https://www.erdosproblems.com/550
Credit: @Harry-Jing

The source (question (2) of Erdős, Faudree, Rousseau and Schelp, Multipartite graph-tree Ramsey numbers,
Ann. New York Acad. Sci. 576 (1989), 146-154) asks: for fixed class sizes `m_1 ≤ ⋯ ≤ m_k`, `n` sufficiently
large, `T` a tree on `n` vertices and `G` the complete multipartite graph with class sizes `m_1, …, m_k`, is
`R(T, G) ≤ (χ(G) - 1) (R(T, K_{m_1, m_2}) - 1) + m_1`?

This edition is a PARTIAL ANSWER: it states the inequality in the case `m_1 = 1`, for every number of classes,
all sizes `1 = m_1 ≤ m_2 ≤ ⋯ ≤ m_k` and every tree on `n ≥ n₀(m_1, …, m_k)` vertices. This case is a
theorem of Erdős, Faudree, Rousseau and Schelp, the authors of the question; the attribution is the one given in
the introduction of E. Li, https://arxiv.org/abs/2606.23659 (they proved the large-tree result when the smallest
class has order 1, and asked about arbitrary fixed class sizes).

NOT covered: smallest class of size `m_1 ≥ 2`. That is the remaining part of the question; an affirmative answer
for it is claimed in the preprint of E. Li linked above.

What was wrong before: the earlier statement used one threshold `M` with `M ≤ m_1` and `M ≤ n`, so that the
largest class could be far larger than the tree, which made it false for a trivial reason. Here the class sizes
are fixed first and the threshold `n₀` for `n` may depend on them, as in the source; it is uniform over all trees.

Conventions:
- `graphRamsey H₁ H₂` is the least `N` such that for every graph `C` on `N` vertices, `C` contains `H₁` or the
  complement of `C` contains `H₂`, as a not necessarily induced subgraph. Such an `N` exists for finite graphs
  by Ramsey's theorem, so the infimum is a minimum.
- There are at least two classes, indexed by `Fin (k + 2)`: the number of classes of the source is `k + 2` here,
  `m_1 = m 0` and `m_2 = m 1`.
- `χ(G)` is `SimpleGraph.chromaticNumber`, valued in `ℕ∞`, so the inequality is stated in `ℕ∞`.
-/

namespace OMA.S_erdos_550_c2

open SimpleGraph

/-- The two-colour graph Ramsey number `R(H₁, H₂)`. -/
noncomputable def graphRamsey {α β : Type} (H₁ : SimpleGraph α) (H₂ : SimpleGraph β) : ℕ :=
  sInf {N : ℕ | ∀ C : SimpleGraph (Fin N), H₁.IsContained C ∨ H₂.IsContained Cᶜ}

/-- The complete multipartite graph with vertex classes of sizes `m i`. -/
def completeMultipartite {ι : Type} (m : ι → ℕ) : SimpleGraph (Σ i : ι, Fin (m i)) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Erdős Problem 550 when the smallest class is a single vertex: for fixed class sizes
`1 = m_1 ≤ m_2 ≤ ⋯` and every sufficiently large tree `T`,
`R(T, K_{m_1, m_2, …}) ≤ (χ - 1) (R(T, K_{m_1, m_2}) - 1) + m_1`. -/
theorem main :
    ∀ (k : ℕ) (m : Fin (k + 2) → ℕ), Monotone m → m 0 = 1 →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
        (graphRamsey T (completeMultipartite m) : ℕ∞) ≤
          ((completeMultipartite m).chromaticNumber - 1) *
            ((graphRamsey T (completeBipartiteGraph (Fin (m 0)) (Fin (m 1))) - 1 : ℕ) : ℕ∞) +
            (m 0 : ℕ∞) := by sorry

end OMA.S_erdos_550_c2
