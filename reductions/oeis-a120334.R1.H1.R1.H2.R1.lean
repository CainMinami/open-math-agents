import OMAReductions.R_oeis_a120334_R1_H1_R1

/-!
Refine H2 at p = 634.
-/

namespace OMA.R_oeis_a120334_R1_H1_R1_H2_R1

open OMA.S_oeis_a120334

def H1 : Prop :=
  ∀ p : ℕ, 317 < p → p ≤ 634 → p.Prime →
    OMA.S_oeis_a120334.IsNearPower p →
    OMA.S_oeis_a120334.MersenneExp p →
    OMA.S_oeis_a120334.WagstaffExp p

def H2 : Prop :=
  ∀ p : ℕ, 634 < p → p.Prime →
    OMA.S_oeis_a120334.IsNearPower p →
    OMA.S_oeis_a120334.MersenneExp p →
    OMA.S_oeis_a120334.WagstaffExp p

theorem main : H1 → H2 → OMA.R_oeis_a120334_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 634
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a120334_R1_H1_R1_H2_R1
