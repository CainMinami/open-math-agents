import OMAReductions.R_oeis_a096291_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a096291_R1_H2_R1_H2_R1

open OMA.S_oeis_a096291

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a096291_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a096291_R1_H2_R1_H2_R1
