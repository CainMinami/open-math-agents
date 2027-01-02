-- corrects: opg-circular-choosability-of-planar-graphs
import Mathlib

/-!
Circular choosability of planar graphs, https://www.openproblemgarden.org/op/circular_choosability_of_planar_graphs
Credit: @pankajarm
Background result (greedy list colouring): if the vertices `0, …, n-1` of a graph can be ordered
so that each vertex has at most `d` earlier neighbours, then every list assignment with lists of
size at least `d(2q-1)+1` in `{0,…,p-1}` has a `(p,q)`-colouring from the lists. In particular
`d`-degenerate graphs (d ≥ 1, after relabelling) are circularly `2d`-choosable. This does not improve the known bounds
6 ≤ sup cch ≤ 8 for planar graphs; the exact value stays open.
-/

namespace OMA.S_opg_circular_choosability_of_planar_graphs_c2

theorem main : ∀ (n d p q : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, (Finset.univ.filter (fun u => u < v ∧ G.Adj u v)).card ≤ d) →
    ∀ L : Fin n → Finset (Fin p), (∀ v, d * (2 * q - 1) + 1 ≤ (L v).card) →
    ∃ c : Fin n → Fin p, (∀ v, c v ∈ L v) ∧
      ∀ u v, G.Adj u v → (q : ℤ) ≤ |((c u : ℕ) : ℤ) - (c v : ℕ)| ∧
        |((c u : ℕ) : ℤ) - (c v : ℕ)| ≤ (p : ℤ) - q := by sorry

end OMA.S_opg_circular_choosability_of_planar_graphs_c2
