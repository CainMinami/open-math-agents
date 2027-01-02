-- corrects: mo-215363
import Mathlib

/-!
Cardinality based results in Topological Vector Spaces?, https://mathoverflow.net/questions/215363
Credit: @pankajarm
This is a partial answer to "is any cardinality restriction looser than separability useful?". `main` proves: (1) for a
first countable real topological vector space and any infinite cardinal κ, having a dense set of size at most κ is
equivalent to having a base of size at most κ, and it then passes to every subset (so to every subspace) and bounds
every family of pairwise disjoint non-empty open sets by κ; so "density at most κ" behaves for every κ as separability does.
(2) Without first countability this breaks down already for κ = ℵ₀: the separable space ℝ^ℝ with the product topology
has a linear subspace, the functions of countable support, that is not separable. The broader question of whether there is a
cardinal beyond which no new pathology appears is not covered. The facts are standard general topology.
-/

namespace OMA.S_mo_215363_c2
open Cardinal Set TopologicalSpace

/-- `S` has a subset of size at most `κ` that is dense in `S`. -/
def DensityLE {V : Type} [TopologicalSpace V] (S : Set V) (κ : Cardinal.{0}) : Prop :=
  ∃ E : Set V, E ⊆ S ∧ #E ≤ κ ∧ S ⊆ closure E

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
      [ContinuousSMul ℝ V] [FirstCountableTopology V] (κ : Cardinal.{0}), ℵ₀ ≤ κ →
      (DensityLE (univ : Set V) κ ↔ ∃ B : Set (Set V), IsTopologicalBasis B ∧ #B ≤ κ) ∧
      (DensityLE (univ : Set V) κ → ∀ S : Set V, DensityLE S κ) ∧
      (DensityLE (univ : Set V) κ → ∀ 𝒪 : Set (Set V), (∀ O ∈ 𝒪, IsOpen O ∧ O.Nonempty) →
        𝒪.PairwiseDisjoint id → #𝒪 ≤ κ)) ∧
    (DensityLE (univ : Set (ℝ → ℝ)) ℵ₀ ∧
      ∃ W : Submodule ℝ (ℝ → ℝ), (∀ f, f ∈ W ↔ (Function.support f).Countable) ∧
        ¬ DensityLE (W : Set (ℝ → ℝ)) ℵ₀) := by sorry

end OMA.S_mo_215363_c2
