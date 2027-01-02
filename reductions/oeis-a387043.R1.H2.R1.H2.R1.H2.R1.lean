import OMAReductions.R_oeis_a387043_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 3670.
-/

namespace OMA.R_oeis_a387043_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a387043

def H1 : Prop :=
  ∀ n : ℕ, 1835 < n → n ≤ 3670 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + prime k + prime (k + 1) + prime (k + 2)

def H2 : Prop :=
  ∀ n : ℕ, 3670 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + prime k + prime (k + 1) + prime (k + 2)

theorem main : H1 → H2 → OMA.R_oeis_a387043_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 3670
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a387043_R1_H2_R1_H2_R1_H2_R1
