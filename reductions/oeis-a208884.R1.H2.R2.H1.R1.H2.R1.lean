import OMAReductions.R_oeis_a208884_R1_H2_R2_H1_R1

/-!
Refine H2 at p = 1206.
-/

namespace OMA.R_oeis_a208884_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a208884

def H1 : Prop :=
  ∀ p : ℕ, 603 < p → p ≤ 1206 → Nat.Prime p →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * p

def H2 : Prop :=
  ∀ p : ℕ, 1206 < p → Nat.Prime p →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * p

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1206
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a208884_R1_H2_R2_H1_R1_H2_R1
