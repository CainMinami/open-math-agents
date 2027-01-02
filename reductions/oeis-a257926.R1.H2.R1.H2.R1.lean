import OMAReductions.R_oeis_a257926_R1_H2_R1

/-!
Refine H2 at n = 400.
-/

namespace OMA.R_oeis_a257926_R1_H2_R1_H2_R1

open OMA.S_oeis_a257926

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 400 → ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n)

theorem main : H1 → H2 → OMA.R_oeis_a257926_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 400
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257926_R1_H2_R1_H2_R1
