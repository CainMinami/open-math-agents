import OMAReductions.R_Erdos665_erdos_665_R3

-- Reduction Erdos665.erdos_665.R3.H2.R1 of step Erdos665.erdos_665.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos665_erdos_665_R3_H2_R1

open Erdos665
open Filter Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ¬ C ≤ 1 ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      ∀ e ∈ H, e.card < n ∧ Real.sqrt n - C < e.card

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ¬ C ≤ 1 ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      ∀ e ∈ H, e.card < n ∧ Real.sqrt n - C < e.card

theorem main : H1 → H2 →
    OMA.R_Erdos665_erdos_665_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos665_erdos_665_R3_H2_R1
