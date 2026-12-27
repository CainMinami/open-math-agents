import OMAReductions.R_arxiv_2408_10447_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2408_10447_R1_H1_R1.H1 := by
  intro lower hle hgt
  exact (not_lt.mpr hle hgt).elim
