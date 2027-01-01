import OMAStatements.S_mo_440253

-- Reduction mo-440253.R1 of Can every homeomorphism of the 4-ball fixing the boundary be approximated by diffeomorphisms smoothly isotopic to the identity?
-- Credit: @adavidzh

namespace OMA.R_mo_440253_R1
open OMA.S_mo_440253
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (h : ball ≃ₜ ball), Nonempty (ball ≃ₜ ball) → (∀ x : ball, ‖(x : E)‖ = 1 → h x = x) →
      ∀ ε : ℝ, 0 < ε →
        ∃ F G : ℝ × E → E, IsRelativeIsotopy F G ∧
          ∀ x : ball, dist (F (1, (x : E))) (h x : E) < ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (h : ball ≃ₜ ball), ¬ Nonempty (ball ≃ₜ ball) → (∀ x : ball, ‖(x : E)‖ = 1 → h x = x) →
      ∀ ε : ℝ, 0 < ε →
        ∃ F G : ℝ × E → E, IsRelativeIsotopy F G ∧
          ∀ x : ball, dist (F (1, (x : E))) (h x : E) < ε

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_440253.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro h
  by_cases hc : Nonempty (ball ≃ₜ ball)
  · exact @h1 h hc
  · exact @h2 h hc

end OMA.R_mo_440253_R1
