import OMAReductions.R_Erdos311_erdos_311_R1_H2_R1

-- Reduction Erdos311.erdos_311.R1.H2.R1.H1.R1 of step Erdos311.erdos_311.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos311_erdos_311_R1_H2_R1_H1_R1

open scoped Real Classical
open Complex Filter Topology MeasureTheory Finset
open OMA.R_Erdos311_erdos_311_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (c₀ : ℝ), c₀ ≤ 1 ∧ 0 < c₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Finset.Icc 1 N, (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) ∧
      |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-c₀ * (N : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∃ (c₀ : ℝ), ¬ c₀ ≤ 1 ∧ 0 < c₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Finset.Icc 1 N, (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) ∧
      |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-c₀ * (N : ℝ))

theorem main : H1 → H2 →
    OMA.R_Erdos311_erdos_311_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c₀, _hc, hrest⟩
  exact ⟨c₀, hrest⟩

end OMA.R_Erdos311_erdos_311_R1_H2_R1_H1_R1
