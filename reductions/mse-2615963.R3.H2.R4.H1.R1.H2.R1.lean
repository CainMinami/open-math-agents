import OMAReductions.R_mse_2615963_R3_H2_R4_H1_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_mse_2615963_R3_H2_R4_H1_R1_H2_R1

open OMA.R_mse_2615963_R3

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 1 → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∀ p ∈ n.primeFactors, (p - 1).Coprime n ∨ (p + 1).Coprime n) → False

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 1 → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∀ p ∈ n.primeFactors, (p - 1).Coprime n ∨ (p + 1).Coprime n) → False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R4_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mse_2615963_R3_H2_R4_H1_R1_H2_R1
