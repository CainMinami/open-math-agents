import OMAReductions.R_oeis_a024451_R1_H2_R1_H4_R1

-- Step oeis-a024451.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a024451.R1.H2.R1.H4.R1
-- Credit: @yidakra
-- The hypotheses bound r from below by 1000000 and from above by 300, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1_H4_R1.H1 := by
  intro r
  intros
  exfalso
  omega
