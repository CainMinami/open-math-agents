import OMAReductions.R_oeis_a099154_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 800.
-/

namespace OMA.R_oeis_a099154_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a099154

def H1 : Prop :=
  ∀ k : ℕ, 400 < k → k ≤ 800 → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k

def H2 : Prop :=
  ∀ k : ℕ, 800 < k → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 800
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a099154_R1_H1_R1_H2_R1_H2_R1
