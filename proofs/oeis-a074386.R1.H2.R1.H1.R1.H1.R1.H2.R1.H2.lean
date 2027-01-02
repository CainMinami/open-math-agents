import OMAReductions.R_oeis_a074386_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Step oeis-a074386.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2
Credit: @Nocitule

The hypotheses contradict each other, so there is nothing to prove.
-/

theorem OMA.solution : OMA.R_oeis_a074386_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro p q k h1 h2
  exact absurd h2 (by omega)
