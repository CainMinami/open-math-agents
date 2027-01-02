import OMAReductions.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1_H2_R1

open SternPrime

def H1 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 600 → IsSternPrime q → q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

def H2 : Prop :=
  ∀ q : ℕ, 600 < q → IsSternPrime q → q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

theorem main : H1 → H2 → OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 600
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1_H2_R1
