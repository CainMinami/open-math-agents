import OMAReductions.R_oeis_a225057_R1_H2_R1

/-!
Refine H2 at n = 100.
-/

namespace OMA.R_oeis_a225057_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 < n → n ≤ 100 → ∃ p : ℕ, Nat.Prime p ∧
    p % 5 ≠ 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧
    ∀ q : ℕ, q.Prime → 11 ≤ q → q ^ 2 ≤ p * 6 ^ n + 1 →
      ¬ (q ∣ p * 6 ^ n - 1) ∧ ¬ (q ∣ p * 6 ^ n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, Nat.Prime p ∧
    p % 5 ≠ 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧
    ∀ q : ℕ, q.Prime → 11 ≤ q → q ^ 2 ≤ p * 6 ^ n + 1 →
      ¬ (q ∣ p * 6 ^ n - 1) ∧ ¬ (q ∣ p * 6 ^ n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a225057_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 100
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a225057_R1_H2_R1_H2_R1
