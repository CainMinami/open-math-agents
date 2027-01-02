import OMAReductions.R_Erdos1004_erdos_1004_R3

-- Reduction Erdos1004.erdos_1004.R3.H2.R1 of step Erdos1004.erdos_1004.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1004_erdos_1004_R3_H2_R1

open Filter Real Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (c : ℝ), c < 0 → c > (0 : ℝ) → ¬ c ≤ 1 → ∀ᶠ x in atTop, ∃ n ≤ x,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

/-- Second half. -/
def H2 : Prop :=
  ∀ (c : ℝ), ¬ (c < 0) → c > (0 : ℝ) → ¬ c ≤ 1 → ∀ᶠ x in atTop, ∃ n ≤ x,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

theorem main : H1 → H2 →
    OMA.R_Erdos1004_erdos_1004_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro c
  by_cases hc : c < 0
  · exact @h1 c hc
  · exact @h2 c hc

end OMA.R_Erdos1004_erdos_1004_R3_H2_R1
