import OMAReductions.R_oeis_a234344_R1_H2_R1

/-!
Refine H2 at n = 15.
-/

namespace OMA.R_oeis_a234344_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 15 → 75 < n →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 2 * b ∧ (2 ^ a + 3 ^ b).Prime

def H2 : Prop :=
  ∀ n : ℕ, 15 < n → 75 < n →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 2 * b ∧ (2 ^ a + 3 ^ b).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234344_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 15
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234344_R1_H2_R1_H2_R1
