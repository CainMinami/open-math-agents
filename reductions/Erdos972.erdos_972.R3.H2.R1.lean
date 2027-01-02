import OMAReductions.R_Erdos972_erdos_972_R3

-- Reduction Erdos972.erdos_972.R3.H2.R1 of step Erdos972.erdos_972.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos972_erdos_972_R3_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (α : ℝ), α < 0 → α > 1 → ¬ α ≤ 2 → Irrational α → (Erdos972.primeSet α).Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (α : ℝ), ¬ (α < 0) → α > 1 → ¬ α ≤ 2 → Irrational α → (Erdos972.primeSet α).Infinite

theorem main : H1 → H2 →
    OMA.R_Erdos972_erdos_972_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro α
  by_cases hc : α < 0
  · exact @h1 α hc
  · exact @h2 α hc

end OMA.R_Erdos972_erdos_972_R3_H2_R1
