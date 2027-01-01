import OMAReductions.R_oeis_a212488_R1_H2_R1

/-!
Refine H2 at n = 16.
-/

namespace OMA.R_oeis_a212488_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 16 → ∃ k : ℕ, 0 < k ∧ k < 5 ^ n ∧ 6 ∣ 5 ^ n - k ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 16 < n → ∃ k : ℕ, 0 < k ∧ k < 5 ^ n ∧ 6 ∣ 5 ^ n - k ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a212488_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 16
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a212488_R1_H2_R1_H2_R1
