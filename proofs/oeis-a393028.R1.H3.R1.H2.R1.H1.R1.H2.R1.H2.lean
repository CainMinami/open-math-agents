import OMAReductions.R_oeis_a393028_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 332 vs t vs 316.

theorem OMA.solution : OMA.R_oeis_a393028_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro t hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
