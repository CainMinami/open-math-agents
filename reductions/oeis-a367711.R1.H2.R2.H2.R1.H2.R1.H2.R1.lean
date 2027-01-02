import OMAReductions.R_oeis_a367711_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 8192.
-/

namespace OMA.R_oeis_a367711_R1_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a367711

def H1 : Prop :=
  ∀ n : ℕ, 4096 < n → n ≤ 8192 → ¬ (a n).Prime → n < a n

def H2 : Prop :=
  ∀ n : ℕ, 8192 < n → ¬ (a n).Prime → n < a n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8192
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a367711_R1_H2_R2_H2_R1_H2_R1_H2_R1
