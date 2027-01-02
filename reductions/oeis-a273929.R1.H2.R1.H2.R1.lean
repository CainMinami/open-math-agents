import OMAReductions.R_oeis_a273929_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a273929_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Squarefree n → n % 8 = 6 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Squarefree n → n % 8 = 6 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

theorem main : H1 → H2 → OMA.R_oeis_a273929_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a273929_R1_H2_R1_H2_R1
