import OMAReductions.R_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109_R1
import Mathlib

/-!
Step is-the-optimal-randomized-canadian-traveller-ratio-k-o-k-p-0109.R1.H1
Credit: @Nocitule

The hypotheses contradict each other, so there is nothing to prove.
-/

theorem OMA.solution : OMA.R_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109_R1.H1 := by
  intro ε h1 h2
  exact absurd h1 (not_lt.2 h2.le)
