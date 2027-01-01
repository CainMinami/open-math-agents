import OMAReductions.R_Erdos572_erdos_572_R2_H2_R1

-- Reduction Erdos572.erdos_572.R2.H2.R1.H2.R1 of step Erdos572.erdos_572.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos572_erdos_572_R2_H2_R1_H2_R1

open OMA.R_Erdos572_erdos_572_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 4 ≤ k → k ≠ 5 → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (k + 1) ≤ C ^ k * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 4 ≤ k → k ≠ 5 → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (k + 1) ≤ C ^ k * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) ^ k

theorem main : H1 → H2 →
    OMA.R_Erdos572_erdos_572_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos572_erdos_572_R2_H2_R1_H2_R1
