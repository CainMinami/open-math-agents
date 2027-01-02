import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1: contradictory hypotheses (list_parity)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  intro hh3
  exfalso
  try clear hh1
  try clear hh2
  try clear v0
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh3
  omega
