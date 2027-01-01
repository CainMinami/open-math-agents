import OMAReductions.R_mo_332147_R1_H2_R1_H2_R1

-- Step mo-332147.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-332147.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
