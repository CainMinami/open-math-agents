import OMAReductions.R_oeis_a342839_R2_H1_R1

/-!
Refine H2 at n = 24002000.
-/

namespace OMA.R_oeis_a342839_R2_H1_R1_H2_R1

open scoped Nat.Prime
open MeasureTheory
open Real

def H1 : Prop :=
  ∀ n : ℕ, 12001000 < n → n ≤ 24002000 → |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t| ≤
      (n:ℝ) / (100 * Real.log (2 * (n:ℝ)) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 24002000 < n → |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t| ≤
      (n:ℝ) / (100 * Real.log (2 * (n:ℝ)) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a342839_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 24002000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a342839_R2_H1_R1_H2_R1
