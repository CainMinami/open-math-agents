import OMAReductions.R_OeisA37274_home_prime_conjecture_R1_H2_R1

/-!
Refine H2 at n = 96.
-/

namespace OMA.R_OeisA37274_home_prime_conjecture_R1_H2_R1_H2_R1

open OeisA37274 Function

def H1 : Prop :=
  ∀ n : ℕ, 48 < n → n ≤ 96 → n % 2 = 1 → n % 5 ≠ 0 → n % 3 ≠ 0 → ReachesPrime n

def H2 : Prop :=
  ∀ n : ℕ, 96 < n → n % 2 = 1 → n % 5 ≠ 0 → n % 3 ≠ 0 → ReachesPrime n

theorem main : H1 → H2 → OMA.R_OeisA37274_home_prime_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 96
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA37274_home_prime_conjecture_R1_H2_R1_H2_R1
