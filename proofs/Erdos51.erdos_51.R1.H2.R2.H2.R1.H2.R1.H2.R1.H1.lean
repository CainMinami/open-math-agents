import OMAReductions.R_Erdos51_erdos_51_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos51.erdos_51.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos51.erdos_51.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro B he ho
  exact absurd he ho
