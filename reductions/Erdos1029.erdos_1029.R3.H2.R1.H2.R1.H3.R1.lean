import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1

-- Reduction Erdos1029.erdos_1029.R3.H2.R1.H2.R1.H3.R1 of step Erdos1029.erdos_1029.R3.H2.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1_H3_R1

open SimpleGraph
open OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N ≤ n →
    classicalRamsey (n+1) n ^ 2 ≤ classicalRamsey n n * classicalRamsey (n+1) (n+1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N ≤ n →
    classicalRamsey (n+1) n ^ 2 ≤ classicalRamsey n n * classicalRamsey (n+1) (n+1)

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1_H3_R1
