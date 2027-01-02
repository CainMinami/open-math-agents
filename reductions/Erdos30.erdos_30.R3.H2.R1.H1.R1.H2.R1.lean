import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H1_R1

-- Reduction Erdos30.erdos_30.R3.H2.R1.H1.R1.H2.R1 of step Erdos30.erdos_30.R3.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1_H2_R1

open Filter
open scoped Pointwise
open OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ε < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ε < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1_H2_R1
