import OMAReductions.R_oeis_a290735_R1_H3_R1

/-!
Refine H2 at k = 612.
-/

namespace OMA.R_oeis_a290735_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 612 → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
      PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m)

def H2 : Prop :=
  ∀ k : ℕ, 612 < k → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
      PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m)

theorem main : H1 → H2 → OMA.R_oeis_a290735_R1_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 612
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290735_R1_H3_R1_H2_R1
