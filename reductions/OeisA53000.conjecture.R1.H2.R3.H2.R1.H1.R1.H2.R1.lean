import OMAReductions.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1

/-!
Refine H2 at n = 22000.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1_H2_R1

open Finset
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 11000 < n → n ≤ 22000 → (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ n^2 < p^3), (p : ℝ)⁻¹) ≤ 5 / 12

def H2 : Prop :=
  ∀ n : ℕ, 22000 < n → (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ n^2 < p^3), (p : ℝ)⁻¹) ≤ 5 / 12

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 22000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1_H2_R1
