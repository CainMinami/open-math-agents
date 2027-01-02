import OMAReductions.R_oeis_a252593_R1_H2_R1_H2_R1

/-!
The hypothesis `600 < d` contradicts `d < 477`, so `H2` holds vacuously.
-/

theorem OMA.solution : OMA.R_oeis_a252593_R1_H2_R1_H2_R1.H2 := by
  intro d hlo hhi
  omega
