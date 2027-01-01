import OMAReductions.R_oeis_a212487_R1_H2_R1

/-!
Refine H2 at n = 612.
-/

namespace OMA.R_oeis_a212487_R1_H2_R1_H2_R1

open OMA.S_oeis_a212487

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 612 → (0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n + k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n + k) * 5 ^ n + 1))

def H2 : Prop :=
  ∀ n : ℕ, 612 < n → (0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n + k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n + k) * 5 ^ n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a212487_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 612
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a212487_R1_H2_R1_H2_R1
