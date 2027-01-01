import OMAReductions.R_oeis_a097588_R1_H2_R1_H3_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a097588_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 1000 < p → p ≤ 10000 →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 1000 < p → p ≤ 10000 →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

theorem main : H1 → H2 → OMA.R_oeis_a097588_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a097588_R1_H2_R1_H3_R1_H2_R1
