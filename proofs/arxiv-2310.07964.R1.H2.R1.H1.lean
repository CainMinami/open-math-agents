import OMAReductions.R_arxiv_2310_07964_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2310_07964_R1_H2_R1.H1 := by
  intro ε hle hgt
  exact (not_lt.mpr hle hgt).elim
