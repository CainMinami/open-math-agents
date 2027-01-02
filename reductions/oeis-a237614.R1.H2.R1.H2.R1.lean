import OMAReductions.R_oeis_a237614_R1_H2_R1

/-!
Refine H2 at n = 2600.
-/

namespace OMA.R_oeis_a237614_R1_H2_R1_H2_R1

open OMA.S_oeis_a237614

def H1 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 2600 → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ n ∣ Nat.primeCounting (k * n)

def H2 : Prop :=
  ∀ n : ℕ, 2600 < n → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ n ∣ Nat.primeCounting (k * n)

theorem main : H1 → H2 → OMA.R_oeis_a237614_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237614_R1_H2_R1_H2_R1
