import OMAStatements.S_k6_minor_free_hom_distinguishing_closed

-- Reduction k6-minor-free-hom-distinguishing-closed.R1 of Is the class of K6-minor-free graphs homomorphism-distinguishing closed?
-- Credit: @adavidzh

namespace OMA.R_k6_minor_free_hom_distinguishing_closed_R1
open OMA.S_k6_minor_free_hom_distinguishing_closed

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)), n % 2 = 0 → HasK6Minor F →
    ∃ (a b : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b)),
      (∀ (m : ℕ) (F' : SimpleGraph (Fin m)), ¬ HasK6Minor F' → hom F' G = hom F' H) ∧
        hom F G ≠ hom F H

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)), n % 2 ≠ 0 → HasK6Minor F →
    ∃ (a b : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b)),
      (∀ (m : ℕ) (F' : SimpleGraph (Fin m)), ¬ HasK6Minor F' → hom F' G = hom F' H) ∧
        hom F G ≠ hom F H

theorem main : H1 → H2 →
    type_of% @OMA.S_k6_minor_free_hom_distinguishing_closed.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n F
  by_cases hc : n % 2 = 0
  · exact @h1 n F hc
  · exact @h2 n F hc

end OMA.R_k6_minor_free_hom_distinguishing_closed_R1
