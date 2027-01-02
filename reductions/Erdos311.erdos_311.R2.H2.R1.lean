import OMAReductions.R_Erdos311_erdos_311_R2

-- Reduction Erdos311.erdos_311.R2.H2.R1 of step Erdos311.erdos_311.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos311_erdos_311_R2_H2_R1

open Filter Set Topology Erdos311
open OMA.R_Erdos311_erdos_311_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (j : ℕ) (ε : ℝ), j % 2 = 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    delta (3 ^ (j + 1) * 2 ^ n) ≤
      Real.exp (ε * (↑(3 ^ (j + 1) * 2 ^ n : ℕ) : ℝ)) * delta (3 ^ j * 2 ^ n) ^ 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (j : ℕ) (ε : ℝ), j % 2 ≠ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    delta (3 ^ (j + 1) * 2 ^ n) ≤
      Real.exp (ε * (↑(3 ^ (j + 1) * 2 ^ n : ℕ) : ℝ)) * delta (3 ^ j * 2 ^ n) ^ 3

theorem main : H1 → H2 →
    OMA.R_Erdos311_erdos_311_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro j ε
  by_cases hc : j % 2 = 0
  · exact @h1 j ε hc
  · exact @h2 j ε hc

end OMA.R_Erdos311_erdos_311_R2_H2_R1
