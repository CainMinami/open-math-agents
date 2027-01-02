import OMAReductions.R_oeis_a129912_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a129912_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a129912
open OMA.S_oeis_a129912

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 256 < p → p % 6 = 1 →
    (∀ t ∈ [2,6,12,30], ¬ (p - t).Prime) →
    ∃ t, InA129912 t ∧ (((p : ℤ) - t).natAbs = 1 ∨
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℤ) - t).natAbs = q)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 256 < p → p % 6 = 1 →
    (∀ t ∈ [2,6,12,30], ¬ (p - t).Prime) →
    ∃ t, InA129912 t ∧ (((p : ℤ) - t).natAbs = 1 ∨
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℤ) - t).natAbs = q)

theorem main : H1 → H2 → OMA.R_oeis_a129912_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a129912_R1_H1_R1_H1_R1_H2_R1
