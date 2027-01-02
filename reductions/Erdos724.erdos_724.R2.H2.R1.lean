import OMAReductions.R_Erdos724_erdos_724_R2

-- Reduction Erdos724.erdos_724.R2.H2.R1 of step Erdos724.erdos_724.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos724_erdos_724_R2_H2_R1

open Erdos724
open Filter Finset

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ¬ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ¬ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos724_erdos_724_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_Erdos724_erdos_724_R2_H2_R1
