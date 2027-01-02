import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R2

-- Reduction Erdos162.erdos_162.R1.H2.R1.H1.R2.H1.R1 of step Erdos162.erdos_162.R1.H2.R1.H1.R2.H1
-- Credit: @adavidzh

open Filter Topology Finset

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2_H1_R1

set_option maxHeartbeats 800000 in
open OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s : ℝ, |s| = 1 → ∃ m : ℕ, n ≤ 3*m ∧ 3*m ≤ 2*n ∧
      s * ((∑ j ∈ range n, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) -
           (∑ j ∈ range m, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) -
           c * ((n : ℝ)^2 - (m : ℝ)^2)) ≤ ε * ((n : ℝ)^2 - (m : ℝ)^2)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s : ℝ, |s| = 1 → ∃ m : ℕ, n ≤ 3*m ∧ 3*m ≤ 2*n ∧
      s * ((∑ j ∈ range n, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) -
           (∑ j ∈ range m, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) -
           c * ((n : ℝ)^2 - (m : ℝ)^2)) ≤ ε * ((n : ℝ)^2 - (m : ℝ)^2)

theorem main : H1 → H2 →
    OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2_H1_R1
