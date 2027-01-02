import OMAReductions.R_mo_495431_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step mo-495431.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-495431.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_mo_495431_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k _ _ he ho
  exact (ho he).elim
