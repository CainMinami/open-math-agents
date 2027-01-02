import OMAReductions.R_oeis_a103959_R1_H2_R1

/-!
Refine H2 at n = 6000.
-/

namespace OMA.R_oeis_a103959_R1_H2_R1_H2_R1

open OMA.S_oeis_a103959

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 6000 → ∃ p : ℕ, p.Prime ∧ p ≤ prime n ∧
      (p = 3 ∨ (3 < p ∧ p % 3 = prime n % 3)) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p →
        q ^ 2 ≤ prime n * p - 2 → ¬ q ∣ prime n * p - 2)

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → ∃ p : ℕ, p.Prime ∧ p ≤ prime n ∧
      (p = 3 ∨ (3 < p ∧ p % 3 = prime n % 3)) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p →
        q ^ 2 ≤ prime n * p - 2 → ¬ q ∣ prime n * p - 2)

theorem main : H1 → H2 → OMA.R_oeis_a103959_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 6000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a103959_R1_H2_R1_H2_R1
