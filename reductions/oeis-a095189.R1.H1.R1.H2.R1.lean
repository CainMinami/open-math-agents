import OMAReductions.R_oeis_a095189_R1_H1_R1

/-!
Refine H2 at n = 620.
-/

namespace OMA.R_oeis_a095189_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 310 < n → n ≤ 620 → Even n →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → Even n →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

theorem main : H1 → H2 → OMA.R_oeis_a095189_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 620
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a095189_R1_H1_R1_H2_R1
