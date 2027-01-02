import OMAReductions.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a256388

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → n % 4 = 2 → n ≠ 2 → (primesFor n).ncard ≠ 1

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → n % 4 = 2 → n ≠ 2 → (primesFor n).ncard ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1_H2_R1
