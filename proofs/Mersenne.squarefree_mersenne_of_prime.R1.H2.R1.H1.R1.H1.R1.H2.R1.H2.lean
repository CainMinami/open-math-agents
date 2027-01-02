import OMAReductions.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The leaf's numeric hypotheses are contradictory, so it holds vacuously. -/

theorem OMA.solution : OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intros
  omega
