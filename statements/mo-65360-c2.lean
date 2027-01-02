-- corrects: mo-65360
import Mathlib

namespace OMA.S_mo_65360_c2
open Set Topology
open scoped Pointwise ContDiff Manifold

/-- Products of bounded length from a compact piece of H and one extra element. -/
def words {G : Type} [Group G] (C : Set G) (g : G) : ℕ → Set G
  | 0 => C ∪ {1, g}
  | n + 1 => let S := words C g n; S ∪ S⁻¹ ∪ S * S

/-- A compact product criterion for all maximal closed subgroups of
second-countable real Lie groups, including disconnected groups.
The compact piece and the length bound may depend on the outside element. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (H : Subgroup G), IsClosed (H : Set G) → H ≠ ⊤ →
      (∀ K : Subgroup G, H < K → IsClosed (K : Set G) → K = ⊤) →
      ((∀ K : Subgroup G, H < K → K = ⊤) ↔
        ∀ g : G, g ∉ H → ∃ C : Set G, C ⊆ H ∧ IsCompact C ∧
          ∃ n : ℕ, (interior (words C g n)).Nonempty) := by sorry

end OMA.S_mo_65360_c2
