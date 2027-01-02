import OMAReductions.R_oeis_a393039_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 300 vs d vs 300.

theorem OMA.solution : OMA.R_oeis_a393039_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro d hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
