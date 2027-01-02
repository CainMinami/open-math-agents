import OMAReductions.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 10192.
-/

namespace OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a384132
open Finset
open Finset
open OMA.S_oeis_a384132

def H1 : Prop :=
  ∀ p : ℕ, 5096 < p → p ≤ 10192 → p.Prime → p%3 = 1 → IsSumOfFourDistinctCubes p

def H2 : Prop :=
  ∀ p : ℕ, 10192 < p → p.Prime → p%3 = 1 → IsSumOfFourDistinctCubes p

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 10192
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1_H2_R1
