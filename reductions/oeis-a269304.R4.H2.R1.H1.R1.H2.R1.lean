import OMAReductions.R_oeis_a269304_R4_H2_R1_H1_R1

/-!
Refine H2 at p = 606.
-/

namespace OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a269304

def H1 : Prop :=
  ∀ p : ℕ, 303 < p → p ≤ 606 → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

def H2 : Prop :=
  ∀ p : ℕ, 606 < p → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R4_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 606
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H2_R1
