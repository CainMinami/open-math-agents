import OMAReductions.R_oeis_a353960_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a353960_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a353960

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 10 < p / p.divisors.card →
    (∃ x : ℕ, 0 < x ∧ x / x.divisors.card = p) →
    ∃ x : ℕ, (0 < x ∧ x / x.divisors.card = p) ∧ ∃ i : ℕ, a (i + 1) = x

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 10 < p / p.divisors.card →
    (∃ x : ℕ, 0 < x ∧ x / x.divisors.card = p) →
    ∃ x : ℕ, (0 < x ∧ x / x.divisors.card = p) ∧ ∃ i : ℕ, a (i + 1) = x

theorem main : H1 → H2 → OMA.R_oeis_a353960_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a353960_R2_H1_R1_H2_R1_H2_R1
