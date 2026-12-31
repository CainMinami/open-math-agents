import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: no N satisfies 300 < N and N ≤ 300.

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro N hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
