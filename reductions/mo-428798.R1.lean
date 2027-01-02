import OMAStatements.S_mo_428798

-- Reduction mo-428798.R1 of Unit distance graphs with large minimum degree
-- Credit: @adavidzh

namespace OMA.R_mo_428798_R1
open OMA.S_mo_428798
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ NoThreeCollinear P ∧
      UnitMinDegreeGE P k ∧
      (P.card : ℝ) ≤ Real.exp (ε * k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ NoThreeCollinear P ∧
      UnitMinDegreeGE P k ∧
      (P.card : ℝ) ≤ Real.exp (ε * k)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_428798.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_mo_428798_R1
