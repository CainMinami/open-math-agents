import OMAReductions.R_Erdos44_erdos_44_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos44.erdos_44.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos44.erdos_44.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos44_erdos_44_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos44_erdos_44_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → 1 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty → IsSidon (A : Set ℕ) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
        IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → 1 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty → IsSidon (A : Set ℕ) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
        IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card

theorem main : H1 → H2 →
    OMA.R_Erdos44_erdos_44_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_Erdos44_erdos_44_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
