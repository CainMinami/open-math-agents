import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1

/-!
Refine H2 at N = 610.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 305 < N → N ≤ 610 → OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f N = 1 + 2 ^ (N - 2)

def H2 : Prop :=
  ∀ N : ℕ, 610 < N → OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f N = 1 + 2 ^ (N - 2)

theorem main : H1 → H2 → OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 610
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1_H2_R1
