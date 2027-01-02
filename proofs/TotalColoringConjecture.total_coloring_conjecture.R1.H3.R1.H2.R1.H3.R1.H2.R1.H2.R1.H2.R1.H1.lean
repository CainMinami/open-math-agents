import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n Δ he ho
  exact (ho he).elim
