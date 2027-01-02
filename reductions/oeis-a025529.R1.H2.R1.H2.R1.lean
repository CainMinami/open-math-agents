import OMAReductions.R_oeis_a025529_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a025529_R1_H2_R1_H2_R1

open OMA.S_oeis_a025529

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ¬ 2 ∣ n → ¬ 9 ∣ n → ¬ IsPrimePow n → ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) < 2 * (n.factorization p : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ¬ 2 ∣ n → ¬ 9 ∣ n → ¬ IsPrimePow n → ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) < 2 * (n.factorization p : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a025529_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a025529_R1_H2_R1_H2_R1
