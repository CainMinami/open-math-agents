import OMAReductions.R_oeis_a201560_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 11.
-/

namespace OMA.R_oeis_a201560_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a201560 Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 11 → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    ∀ k : ℕ, 2 ≤ k → (∑ p ∈ n.primeFactors, n/p) = k*n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      k+1 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+(k+1) ≤ n.primeFactors.card) →
    5100000 < n.primeFactors.card → 30000000 ≤ Nat.log 10 n → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 11 < n → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    ∀ k : ℕ, 2 ≤ k → (∑ p ∈ n.primeFactors, n/p) = k*n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      k+1 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+(k+1) ≤ n.primeFactors.card) →
    5100000 < n.primeFactors.card → 30000000 ≤ Nat.log 10 n → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a201560_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 11
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a201560_R1_H2_R1_H2_R1_H2_R1
