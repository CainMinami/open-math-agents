import OMAReductions.R_Erdos933_erdos_933_R2_H1_R1

-- Reduction Erdos933.erdos_933.R2.H1.R1.H2.R1 of step Erdos933.erdos_933.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos933_erdos_933_R2_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (K : ℕ), K % 2 = 0 → ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ a ≤ 2 * 3^(b-1) ∧
    let r := 2^(2 * 3^(b-1) - a) % 3^b
    K * min r (3^b-r) * (a+b) < 3^b

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : ℕ), K % 2 ≠ 0 → ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ a ≤ 2 * 3^(b-1) ∧
    let r := 2^(2 * 3^(b-1) - a) % 3^b
    K * min r (3^b-r) * (a+b) < 3^b

theorem main : H1 → H2 →
    OMA.R_Erdos933_erdos_933_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : K % 2 = 0
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_Erdos933_erdos_933_R2_H1_R1_H2_R1
