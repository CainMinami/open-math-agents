import OMAReductions.R_oeis_a107360_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 612.
-/

namespace OMA.R_oeis_a107360_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a107360

def H1 : Prop :=
  ∀ p : ℕ, 306 < p → p ≤ 612 → p.Prime → p % 3 = 2 → ¬ (2*p+1).Prime → ¬ NA p →
    ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p

def H2 : Prop :=
  ∀ p : ℕ, 612 < p → p.Prime → p % 3 = 2 → ¬ (2*p+1).Prime → ¬ NA p →
    ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p

theorem main : H1 → H2 → OMA.R_oeis_a107360_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 612
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a107360_R1_H3_R1_H2_R1_H2_R1
