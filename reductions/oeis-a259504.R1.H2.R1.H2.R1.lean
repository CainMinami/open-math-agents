import OMAReductions.R_oeis_a259504_R1_H2_R1

/-!
Refine H2 at B = 600.
-/

namespace OMA.R_oeis_a259504_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 600 → ∃ (S : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ S, B < n ∧ 0 ≤ w n) ∧
    (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if (3*n+1).Prime then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (10*n+3) = 2 then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (4*n+1) = 2 then w n else 0)

def H2 : Prop :=
  ∀ B : ℕ, 600 < B → ∃ (S : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ S, B < n ∧ 0 ≤ w n) ∧
    (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if (3*n+1).Prime then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (10*n+3) = 2 then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (4*n+1) = 2 then w n else 0)

theorem main : H1 → H2 → OMA.R_oeis_a259504_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 600
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a259504_R1_H2_R1_H2_R1
