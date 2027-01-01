import OMAReductions.R_oeis_a234308_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 670.
-/

namespace OMA.R_oeis_a234308_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 335 < n → n ≤ 670 → (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
      (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
      (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 670 < n → (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
      (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
      (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 670
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234308_R1_H2_R1_H2_R1_H2_R1
