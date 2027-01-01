import OMAStatements.S_ripley_statistic_for_lattice_points_on_the_sphere_p_0094

-- Reduction ripley-statistic-for-lattice-points-on-the-sphere-p-0094.R1 of Ripley statistic for lattice points on the sphere
-- Credit: @adavidzh

namespace OMA.R_ripley_statistic_for_lattice_points_on_the_sphere_p_0094_R1
open OMA.S_ripley_statistic_for_lattice_points_on_the_sphere_p_0094

/-- First half. -/
def H1 : Prop :=
  ∀ (ε δ : ℝ), ε < 0 → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Squarefree n →
    n % 8 ≠ 7 → ∀ r : ℝ, ((E n).ncard : ℝ) ^ (-1 + ε) ≤ r → r ≤ 2 →
      |(K n r : ℝ) / (((E n).ncard : ℝ) ^ 2 * r ^ 2 / 4) - 1| < δ

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε δ : ℝ), ¬ (ε < 0) → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Squarefree n →
    n % 8 ≠ 7 → ∀ r : ℝ, ((E n).ncard : ℝ) ^ (-1 + ε) ≤ r → r ≤ 2 →
      |(K n r : ℝ) / (((E n).ncard : ℝ) ^ 2 * r ^ 2 / 4) - 1| < δ

theorem main : H1 → H2 →
    type_of% @OMA.S_ripley_statistic_for_lattice_points_on_the_sphere_p_0094.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε δ
  by_cases hc : ε < 0
  · exact @h1 ε δ hc
  · exact @h2 ε δ hc

end OMA.R_ripley_statistic_for_lattice_points_on_the_sphere_p_0094_R1
