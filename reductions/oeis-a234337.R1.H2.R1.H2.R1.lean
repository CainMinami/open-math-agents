import OMAReductions.R_oeis_a234337_R1_H2_R1

/-!
Refine H2 at b = 600.
-/

namespace OMA.R_oeis_a234337_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ b : ℕ, 300 < b → b ≤ 600 → b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

def H2 : Prop :=
  ∀ b : ℕ, 600 < b → b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234337_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 600
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234337_R1_H2_R1_H2_R1
