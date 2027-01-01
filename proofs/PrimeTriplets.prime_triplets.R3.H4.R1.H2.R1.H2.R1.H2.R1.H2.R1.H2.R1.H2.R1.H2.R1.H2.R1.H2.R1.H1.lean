import OMAReductions.R_PrimeTriplets_prime_triplets_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- Vacuous: the hypotheses `M % 2 = 0` and `M % 2 ≠ 0` contradict each other. -/

theorem OMA.solution : OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M h0 h1
  exact absurd h0 h1
