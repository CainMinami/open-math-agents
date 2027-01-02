import OMAReductions.R_Erdos855_erdos_855_R4

-- Reduction Erdos855.erdos_855.R4.H2.R1 of step Erdos855.erdos_855.R4.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos855_erdos_855_R4_H2_R1

open Filter Finset
open scoped Topology Nat.Prime BigOperators
open OMA.R_Erdos855_erdos_855_R4

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ x y : ℕ, N ≤ y → y ≤ x →
  (y : ℝ) * (Real.log ((x : ℝ)+2))^5 < x →
    π (x+y) ≤ π x + π y

/- ### Elementary defect estimate -/

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ x y : ℕ, N ≤ y → y ≤ x →
  (y : ℝ) * (Real.log ((x : ℝ)+2))^5 < x →
    π (x+y) ≤ π x + π y

/- ### Elementary defect estimate -/

theorem main : H1 → H2 →
    OMA.R_Erdos855_erdos_855_R4.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos855_erdos_855_R4_H2_R1
