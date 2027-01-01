import OMAReductions.R_oeis_a358268_R1_H2_R1

/-!
Refine H2 at B = 608.
-/

namespace OMA.R_oeis_a358268_R1_H2_R1_H2_R1

open OMA.S_oeis_a358268

def H1 : Prop :=
  ∀ B : ℕ, 304 < B → B ≤ 608 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 4 ≤ k → k < B →
    binWeight (k ^ n) ≠ n * binWeight k

def H2 : Prop :=
  ∀ B : ℕ, 608 < B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 4 ≤ k → k < B →
    binWeight (k ^ n) ≠ n * binWeight k

theorem main : H1 → H2 → OMA.R_oeis_a358268_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 608
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a358268_R1_H2_R1_H2_R1
