import OMAReductions.R_oeis_a247225_R2_H3_R1_H2_R1

/-!
Refine H2 at r = 616.
-/

namespace OMA.R_oeis_a247225_R2_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a247225 (terms)

def H1 : Prop :=
  ∀ r : ℕ, 308 < r → r ≤ 616 → let l := terms (3 * r)
    Even (l.getD 2 0) →
    ∀ o : ℕ, Odd o → 1 < o → ¬ o.Prime → o ∉ l →
      ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
        Nat.Coprime e (l.getD 0 0 * l.getD 1 0)

def H2 : Prop :=
  ∀ r : ℕ, 616 < r → let l := terms (3 * r)
    Even (l.getD 2 0) →
    ∀ o : ℕ, Odd o → 1 < o → ¬ o.Prime → o ∉ l →
      ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
        Nat.Coprime e (l.getD 0 0 * l.getD 1 0)

theorem main : H1 → H2 → OMA.R_oeis_a247225_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 616
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247225_R2_H3_R1_H2_R1_H2_R1
