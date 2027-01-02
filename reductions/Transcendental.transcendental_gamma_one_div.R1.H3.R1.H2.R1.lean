import OMAReductions.R_Transcendental_transcendental_gamma_one_div_R1_H3_R1

/-!
Refine H2 at n = 610.
-/

namespace OMA.R_Transcendental_transcendental_gamma_one_div_R1_H3_R1_H2_R1

open Polynomial Complex Finset MeasureTheory

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 610 → n ≠ 6 → Transcendental ℚ (1 / (n : ℝ)).Gamma

def H2 : Prop :=
  ∀ n : ℕ, 610 < n → n ≠ 6 → Transcendental ℚ (1 / (n : ℝ)).Gamma

theorem main : H1 → H2 → OMA.R_Transcendental_transcendental_gamma_one_div_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 610
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Transcendental_transcendental_gamma_one_div_R1_H3_R1_H2_R1
