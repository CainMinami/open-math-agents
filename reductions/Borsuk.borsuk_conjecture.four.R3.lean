import FormalConjectures.Wikipedia.BorsukConjecture

namespace OMA.R_Borsuk_borsuk_conjecture_four_R3

/-- Dilation-invariance reduction: proving Borsuk's conjecture in `ℝ⁴` for unit-diameter sets
implies it for all bounded nontrivial subsets of `ℝ⁴`. -/
def H1 : Prop :=
  (∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
      Metric.ediam s = 1 → Borsuk.HasBorsukCover 5 s) →
    ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
      Borsuk.HasBorsukCover 5 s

/-- Borsuk's conjecture in `ℝ⁴` restricted to subsets of unit extended diameter. -/
def H2 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
    Metric.ediam s = 1 → Borsuk.HasBorsukCover 5 s

theorem main : H1 → H2 → type_of% @Borsuk.borsuk_conjecture.four := by
  intro h1 h2
  exact h1 h2

end OMA.R_Borsuk_borsuk_conjecture_four_R3
