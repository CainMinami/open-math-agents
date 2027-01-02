import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_hilbert_s_sixteenth_problem

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1_H2_R1_H2_R1
