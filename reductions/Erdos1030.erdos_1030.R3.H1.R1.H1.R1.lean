import OMAReductions.R_Erdos1030_erdos_1030_R3_H1_R1

-- Reduction Erdos1030.erdos_1030.R3.H1.R1.H1.R1 of step Erdos1030.erdos_1030.R3.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R3_H1_R1_H1_R1

open Finset SimpleGraph
open OMA.R_Erdos1030_erdos_1030_R3_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ k : ℕ, 1 ≤ k →
    k * (classicalRamsey (k+2) (k+1) * classicalRamsey k k) ≤
    k * (classicalRamsey (k+1) (k+1) * classicalRamsey (k+1) k) +
    C * (classicalRamsey (k+1) (k+1) * classicalRamsey k k)

-- Among the 3m² indices in [m²,4m²), at most Bm jumps are larger than A/m⁴.

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k →
    k * (classicalRamsey (k+2) (k+1) * classicalRamsey k k) ≤
    k * (classicalRamsey (k+1) (k+1) * classicalRamsey (k+1) k) +
    C * (classicalRamsey (k+1) (k+1) * classicalRamsey k k)

-- Among the 3m² indices in [m²,4m²), at most Bm jumps are larger than A/m⁴.

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R3_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos1030_erdos_1030_R3_H1_R1_H1_R1
