import OMAReductions.R_oeis_a364608_R1_H2_R1

/-!
Refine H2 at n = 2600.
-/

namespace OMA.R_oeis_a364608_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 2600 → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) → ∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1

def H2 : Prop :=
  ∀ n : ℕ, 2600 < n → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) → ∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1

theorem main : H1 → H2 → OMA.R_oeis_a364608_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a364608_R1_H2_R1_H2_R1
