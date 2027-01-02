import OMAReductions.R_oeis_a300139_R1_H3_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a300139_R1_H3_R1_H2_R1

open OMA.S_oeis_a300139

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          (∃ s : ℤ, 3 * (x : ℤ) - y = 2 * s ^ 2) ∧ (IsSquare (5 * x) ∨ IsSquare y)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          (∃ s : ℤ, 3 * (x : ℤ) - y = 2 * s ^ 2) ∧ (IsSquare (5 * x) ∨ IsSquare y)

theorem main : H1 → H2 → OMA.R_oeis_a300139_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a300139_R1_H3_R1_H2_R1
