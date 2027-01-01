import OMAReductions.R_mo_381453_R1_H3_R1

/-!
Refine H2 at x = 614.
-/

namespace OMA.R_mo_381453_R1_H3_R1_H2_R1

open OMA.S_mo_381453 ArithmeticFunction Finset

def H1 : Prop :=
  ∀ x : ℕ, 307 < x → x ≤ 614 → ((∑ i ∈ Icc 1 x, M (x/i)^2 : ℤ) : ℝ) < Real.log x.factorial

def H2 : Prop :=
  ∀ x : ℕ, 614 < x → ((∑ i ∈ Icc 1 x, M (x/i)^2 : ℤ) : ℝ) < Real.log x.factorial

theorem main : H1 → H2 → OMA.R_mo_381453_R1_H3_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 614
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_mo_381453_R1_H3_R1_H2_R1
