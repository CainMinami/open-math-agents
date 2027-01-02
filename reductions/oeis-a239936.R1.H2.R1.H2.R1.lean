import OMAReductions.R_oeis_a239936_R1_H2_R1

/-!
Refine H2 at n = 2000.
-/

namespace OMA.R_oeis_a239936_R1_H2_R1_H2_R1

open OMA.S_oeis_a239936

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → ¬ ((q n + 1).Prime ∨ (q n + 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (p k + q n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ¬ ((q n + 1).Prime ∨ (q n + 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (p k + q n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239936_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a239936_R1_H2_R1_H2_R1
