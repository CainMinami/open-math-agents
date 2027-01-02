import FormalConjectures.Wikipedia.Kakeya

namespace OMA.R_Kakeya_kakeya_3d_R3

/-- Translation-invariance reduction: proving the three-dimensional Kakeya conjecture for Kakeya
sets containing the origin implies it for all Kakeya sets in `ℝ³`. -/
def H1 : Prop :=
  (∀ S : Set (EuclideanSpace ℝ (Fin 3)), Kakeya.IsKakeya S →
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ S → dimH S = 3) →
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), Kakeya.IsKakeya S → dimH S = 3

/-- The three-dimensional Kakeya conjecture restricted to Kakeya sets containing the origin. -/
def H2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 3)), Kakeya.IsKakeya S →
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ S → dimH S = 3

theorem main : H1 → H2 → type_of% @Kakeya.kakeya_3d := by
  intro h1 h2
  exact h1 h2

end OMA.R_Kakeya_kakeya_3d_R3
