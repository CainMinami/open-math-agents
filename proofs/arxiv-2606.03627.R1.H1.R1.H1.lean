import OMAReductions.R_arxiv_2606_03627_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2606_03627_R1_H1_R1.H1 := by
  intro e hle hgt
  exact (not_lt.mpr hle hgt).elim
