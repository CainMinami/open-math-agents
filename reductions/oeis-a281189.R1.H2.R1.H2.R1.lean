import OMAReductions.R_oeis_a281189_R1_H2_R1

/-!
Refine H2 at n = 24.
-/

namespace OMA.R_oeis_a281189_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n ≤ 24 → ∃ q x k l : ℕ,
    q.Prime ∧ (1 + (2 * n) ^ l * x).Prime ∧
      q < (2 * n) ^ l ∧ x < (2 * n) ^ k ∧ q * x = x + (2 * n) ^ k

def H2 : Prop :=
  ∀ n : ℕ, 24 < n → ∃ q x k l : ℕ,
    q.Prime ∧ (1 + (2 * n) ^ l * x).Prime ∧
      q < (2 * n) ^ l ∧ x < (2 * n) ^ k ∧ q * x = x + (2 * n) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a281189_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 24
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a281189_R1_H2_R1_H2_R1
