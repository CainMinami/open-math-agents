import OMAReductions.R_OeisA210186_conjecture_1_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (604, 1208] at n = 906.
-/

namespace OMA.R_OeisA210186_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Finset UniqueFactorizationMonoid OeisA210186

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 906 → Odd (a n) →
    (∃ p ∈ (a n).primeFactors, Nat.nth Nat.Prime (n - 1) ≤ p ∧ 3 * p ≤ a n) → False

def H2 : Prop :=
  ∀ n : ℕ, 906 < n → n ≤ 1208 → Odd (a n) →
    (∃ p ∈ (a n).primeFactors, Nat.nth Nat.Prime (n - 1) ≤ p ∧ 3 * p ≤ a n) → False

theorem main : H1 → H2 → OMA.R_OeisA210186_conjecture_1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 906
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA210186_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H1_R1
