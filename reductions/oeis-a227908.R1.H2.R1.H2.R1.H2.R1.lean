import OMAReductions.R_oeis_a227908_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 2002000.
-/

namespace OMA.R_oeis_a227908_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1001000 < n → n ≤ 2002000 → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2002000 < n → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227908_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2002000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227908_R1_H2_R1_H2_R1_H2_R1
