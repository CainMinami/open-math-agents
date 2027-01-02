import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos425.erdos_425.parts.ii.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
