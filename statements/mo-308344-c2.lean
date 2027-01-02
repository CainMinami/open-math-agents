-- corrects: mo-308344
import Mathlib

/-!
Partitioning the vertices of a graph into induced trees, https://mathoverflow.net/questions/308344
Credit: @pankajarm
Background result on partitions of the vertex set into two induced trees (`A` and `Aᶜ` both induce trees):
(1) every graph with such a partition is 4-colourable (each tree is 2-colourable); (2) the complete graph
on `Fin n` has such a partition iff `2 ≤ n ≤ 4`; (3) `K_4`, which has one, is not 3-colourable, so 4 is sharp.
The question asks for terminology and literature; that, and Royle's dual-Hamiltonicity criterion for
plane graphs, are not covered.
-/

namespace OMA.S_mo_308344_c2

theorem main :
    (∀ {V : Type} (G : SimpleGraph V) (A : Set V),
      (G.induce A).IsTree → (G.induce Aᶜ).IsTree → G.Colorable 4) ∧
    (∀ n : ℕ, (∃ A : Set (Fin n), ((⊤ : SimpleGraph (Fin n)).induce A).IsTree ∧
        ((⊤ : SimpleGraph (Fin n)).induce Aᶜ).IsTree) ↔ 2 ≤ n ∧ n ≤ 4) ∧
    ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by sorry

end OMA.S_mo_308344_c2
