import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4.H1 := fun t s h e r => by
  have := sub_ne_zero.2 (e 0).2.1.symm
  have := sub_ne_zero.2 (e 0).2.2.2.1.symm
  have := sub_ne_zero.2 (e 2).2.2.2.2
  have := (e 2).1
  have := (e 1).2.2.1
  field_simp
  linear_combination (1 - t 1) * s 1 * (t 2 - s 2) * r 0 - s 0 * (1 - t 0) * (t 2 - s 2 * t 2) * r 1 + s 0 * (1 - t 0) * s 1 * (1 - t 1) * r 2
