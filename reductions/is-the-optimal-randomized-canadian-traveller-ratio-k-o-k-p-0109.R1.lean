import OMAStatements.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109

-- Reduction is-the-optimal-randomized-canadian-traveller-ratio-k-o-k-p-0109.R1 of Is the optimal randomized Canadian Traveller ratio k + o(k)?
-- Credit: @adavidzh

namespace OMA.R_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109_R1
open OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109
open scoped ENNReal

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ M : RoadMap, reachable M ∅ →
      ∃ A : PMF (Policy M), ∀ F : Finset (Fin M.m), F.card ≤ k → reachable M F →
        expected M A F ≤ ENNReal.ofReal ((1 + ε) * (k : ℝ)) * distance M F none

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ M : RoadMap, reachable M ∅ →
      ∃ A : PMF (Policy M), ∀ F : Finset (Fin M.m), F.card ≤ k → reachable M F →
        expected M A F ≤ ENNReal.ofReal ((1 + ε) * (k : ℝ)) * distance M F none

theorem main : H1 → H2 →
    type_of% @OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109_R1
