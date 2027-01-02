import OMAReductions.R_oeis_a215895_R1_H2_R1

/-!
Refine H2 at p = 189065594.
-/

namespace OMA.R_oeis_a215895_R1_H2_R1_H2_R1

open OMA.S_oeis_a215895

def H1 : Prop :=
  ∀ p : ℕ, 94532797 < p → p ≤ 189065594 → p.Prime → ∃ t ∈ Finset.Icc 1 (p/90), (p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime

def H2 : Prop :=
  ∀ p : ℕ, 189065594 < p → p.Prime → ∃ t ∈ Finset.Icc 1 (p/90), (p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a215895_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 189065594
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a215895_R1_H2_R1_H2_R1
