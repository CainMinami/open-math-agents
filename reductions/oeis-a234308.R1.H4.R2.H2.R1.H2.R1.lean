import OMAReductions.R_oeis_a234308_R1_H4_R2_H2_R1

/-!
Refine H2 at n = 760.
-/

namespace OMA.R_oeis_a234308_R1_H4_R2_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 380 < n → n ≤ 760 → ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 760 < n → ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H4_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 760
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234308_R1_H4_R2_H2_R1_H2_R1
