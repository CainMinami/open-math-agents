import OMAReductions.R_Erdos627_erdos_627_R2

-- Reduction Erdos627.erdos_627.R2.H2.R1 of step Erdos627.erdos_627.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos627_erdos_627_R2_H2_R1

open Erdos627
open Filter SimpleGraph
open scoped Topology Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∃ (L : ℝ), L ≤ 1 ∧ ¬ L ≤ 1 ∧ Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L)

/-- Second half. -/
def H2 : Prop :=
  ∃ (L : ℝ), ¬ L ≤ 1 ∧ ¬ L ≤ 1 ∧ Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L)

theorem main : H1 → H2 →
    OMA.R_Erdos627_erdos_627_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨L, _hc, hrest⟩
  exact ⟨L, hrest⟩

end OMA.R_Erdos627_erdos_627_R2_H2_R1
