import OMAReductions.R_oeis_a095189_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (606, 1212] at n = 909.
-/

namespace OMA.R_oeis_a095189_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 909 → Odd n → n ≠ 5 → n ≠ 7 →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 909 < n → n ≤ 1212 → Odd n → n ≠ 5 → n ≠ 7 →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

theorem main : H1 → H2 → OMA.R_oeis_a095189_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 909
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a095189_R1_H2_R1_H2_R1_H2_R1_H1_R1
