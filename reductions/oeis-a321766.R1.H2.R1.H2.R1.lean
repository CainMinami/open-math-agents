import OMAReductions.R_oeis_a321766_R1_H2_R1

/-!
Refine H2 at n = 5800.
-/

namespace OMA.R_oeis_a321766_R1_H2_R1_H2_R1

open OMA.S_oeis_a321766

def H1 : Prop :=
  ∀ n : ℕ, 2900 < n → n ≤ 5800 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 5800 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a321766_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 5800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321766_R1_H2_R1_H2_R1
