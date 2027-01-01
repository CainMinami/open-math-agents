import OMAReductions.R_oeis_a234347_R1_H2_R1

/-!
Refine H2 at n = 13.
-/

namespace OMA.R_oeis_a234347_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 13 → 74 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (3 ^ k + 3 ^ (Nat.totient (n - k) / 2) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 13 < n → 74 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (3 ^ k + 3 ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234347_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 13
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234347_R1_H2_R1_H2_R1
