import OMAReductions.R_wp_torsion_conjecture_R1

-- Reduction wp-torsion-conjecture.R1.H3.R1 of step wp-torsion-conjecture.R1.H3
-- Credit: @adavidzh


namespace OMA.R_wp_torsion_conjecture_R1_H3_R1

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open OMA.R_wp_torsion_conjecture_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (n : ℕ), Nonempty K → 0 < n →
    ∀ (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
      [IsProper A.hom] [GeometricallyIntegral A.hom],
      topologicalKrullDim A.left = (g : WithBot ℕ∞) →
      ({x : (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A) | x ^ n = 1} : Set _).encard
        ≤ ((n ^ (2 * g) : ℕ) : ℕ∞)

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (n : ℕ), ¬ Nonempty K → 0 < n →
    ∀ (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
      [IsProper A.hom] [GeometricallyIntegral A.hom],
      topologicalKrullDim A.left = (g : WithBot ℕ∞) →
      ({x : (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A) | x ^ n = 1} : Set _).encard
        ≤ ((n ^ (2 * g) : ℕ) : ℕ∞)

theorem main : H1 → H2 →
    OMA.R_wp_torsion_conjecture_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 g n
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 g n hc
  · exact @h2 K _inst1 _inst2 g n hc

end OMA.R_wp_torsion_conjecture_R1_H3_R1
