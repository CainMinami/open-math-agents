import OMAReductions.R_oeis_a239963_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 100600.
-/

namespace OMA.R_oeis_a239963_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a239963

def H1 : Prop :=
  ∀ p : ℕ, 50300 < p → p ≤ 100600 → p.Prime →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

def H2 : Prop :=
  ∀ p : ℕ, 100600 < p → p.Prime →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

theorem main : H1 → H2 → OMA.R_oeis_a239963_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 100600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a239963_R1_H2_R1_H2_R1_H2_R1
