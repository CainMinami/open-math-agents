import OMAReductions.R_oeis_a234200_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_oeis_a234200_R1_H2_R1_H2_R1

open ArithmeticFunction
open OMA.S_oeis_a234200

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → n ≠ 9 → n ≠ 29 →
          ∃ k, 0 < k ∧ k < n ∧ (k * sigma 1 (n - k) - 1).Prime ∧ (k * sigma 1 (n - k) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → n ≠ 9 → n ≠ 29 →
          ∃ k, 0 < k ∧ k < n ∧ (k * sigma 1 (n - k) - 1).Prime ∧ (k * sigma 1 (n - k) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234200_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234200_R1_H2_R1_H2_R1
