import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at i = 900.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ i j s t : ℕ, 600 < i → i ≤ 900 → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

def H2 : Prop :=
  ∀ i j s t : ℕ, 900 < i → i ≤ 1200 → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 i j s t hlo hhi
  by_cases h : i ≤ 900
  · exact h1 i j s t hlo h
  · exact h2 i j s t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
