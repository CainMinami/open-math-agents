import FormalConjectures.Wikipedia.BorsukConjecture

namespace OMA.R_Borsuk_borsuk_conjecture_four_R4

/-- Translation-invariance reduction: proving Borsuk's conjecture in `ℝ⁴` for sets containing
the origin implies it for all bounded nontrivial subsets of `ℝ⁴`. -/
def H1 : Prop :=
  (∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ s → Borsuk.HasBorsukCover 5 s) →
    ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
      Borsuk.HasBorsukCover 5 s

/-- Borsuk's conjecture in `ℝ⁴` restricted to subsets containing the origin. -/
def H2 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ s → Borsuk.HasBorsukCover 5 s

theorem main : H1 → H2 → type_of% @Borsuk.borsuk_conjecture.four := by
  intro h1 h2
  exact h1 h2

end OMA.R_Borsuk_borsuk_conjecture_four_R4
