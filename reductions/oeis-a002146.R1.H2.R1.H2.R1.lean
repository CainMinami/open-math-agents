import OMAReductions.R_oeis_a002146_R1_H2_R1

/-!
Refine H2 at n = 100.
-/

namespace OMA.R_oeis_a002146_R1_H2_R1_H2_R1

open OMA.S_oeis_a002146

def H1 : Prop :=
  ∀ n : ℕ, 50 < n → n ≤ 100 → ∃ r : ℕ, r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ r : ℕ, r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002146_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 100
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002146_R1_H2_R1_H2_R1
