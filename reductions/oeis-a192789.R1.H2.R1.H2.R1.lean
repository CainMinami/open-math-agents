import OMAReductions.R_oeis_a192789_R1_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a192789_R1_H2_R1_H2_R1

open OMA.S_oeis_a192789

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → pr n % 12 = 1 → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → pr n % 12 = 1 → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c

theorem main : H1 → H2 → OMA.R_oeis_a192789_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a192789_R1_H2_R1_H2_R1
