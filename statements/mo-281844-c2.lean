-- corrects: mo-281844
import Mathlib

/-!
# Homotopy invariance of numerable fiber bundles (Dold, Corollary 7.10)

Source: https://mathoverflow.net/questions/281844

Let `π : E → B` be a numerable topological fiber bundle with fiber `F`: there exist an index type
`ι`, a locally finite partition of unity `ρ : PartitionOfUnity ι B`, and a family of local
trivializations `triv : ι → Trivialization F π` such that `Function.support (ρ i) ⊆ (triv i).baseSet`
for every `i : ι`.

Then for any topological space `X` (with no paracompactness assumption) and any two homotopic
continuous maps `f g : C(X, B)`, the pullback fiber bundles `f^* E` and `g^* E` are isomorphic as
bundles over `X` (there exists a homeomorphism commuting with the projection to `X`).
-/

namespace OMA.S_mo_281844_c2

/-- The total space of the pullback of `π : E → B` along `f : X → B`, equipped with the subspace
topology from `X × E`. -/
abbrev Pullback {X B E : Type} (π : E → B) (f : X → B) : Type :=
  {p : X × E // f p.1 = π p.2}

/-- A continuous map `π : E → B` is a numerable fiber bundle with fiber `F` if `B` admits a
locally finite partition of unity subordinate (in Dold's sense) to a trivializing open cover. -/
def IsNumerableFiberBundle {E B F : Type} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] (π : E → B) : Prop :=
  Continuous π ∧
  ∃ (ι : Type) (ρ : PartitionOfUnity ι B) (triv : ι → Bundle.Trivialization F π),
    ∀ i : ι, Function.support (ρ i) ⊆ (triv i).baseSet

theorem main :
    ∀ {E B F X : Type} [TopologicalSpace E] [TopologicalSpace B]
      [TopologicalSpace F] [TopologicalSpace X]
      (π : E → B), IsNumerableFiberBundle (F := F) π →
      ∀ (f g : C(X, B)), ContinuousMap.Homotopic f g →
      ∃ φ : Pullback π f ≃ₜ Pullback π g, ∀ p : Pullback π f, (φ p).1.1 = p.1.1 := by
  sorry

end OMA.S_mo_281844_c2
