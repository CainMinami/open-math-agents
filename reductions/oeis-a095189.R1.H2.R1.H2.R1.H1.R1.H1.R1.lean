import OMAReductions.R_oeis_a095189_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (303, 454] at n = 378.
-/

namespace OMA.R_oeis_a095189_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 378 → Odd n → n ≠ 5 → n ≠ 7 →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 378 < n → n ≤ 454 → Odd n → n ≠ 5 → n ≠ 7 →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

theorem main : H1 → H2 → OMA.R_oeis_a095189_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 378
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a095189_R1_H2_R1_H2_R1_H1_R1_H1_R1
