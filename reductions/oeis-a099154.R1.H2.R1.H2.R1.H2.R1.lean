import OMAReductions.R_oeis_a099154_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1000.
-/

namespace OMA.R_oeis_a099154_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a099154

def H1 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 1000 → k ≠ 214 → 2 ≤ twinPrimesInSquareInterval k

def H2 : Prop :=
  ∀ k : ℕ, 1000 < k → k ≠ 214 → 2 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1000
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a099154_R1_H2_R1_H2_R1_H2_R1
