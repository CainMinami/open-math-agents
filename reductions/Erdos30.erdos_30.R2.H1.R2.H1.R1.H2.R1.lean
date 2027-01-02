import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2_H1_R1

-- Reduction Erdos30.erdos_30.R2.H1.R2.H1.R1.H2.R1 of step Erdos30.erdos_30.R2.H1.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H1_R2_H1_R1_H2_R1

open OMA.R_Erdos30_erdos_30_R2_H1_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → (21 : ℝ) / 40 < δ → δ < 1 →
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 12) < Chebyshev.theta (n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → (21 : ℝ) / 40 < δ → δ < 1 →
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 12) < Chebyshev.theta (n : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Erdos30_erdos_30_R2_H1_R2_H1_R1_H2_R1
