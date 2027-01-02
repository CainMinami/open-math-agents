import OMAReductions.R_oeis_a004642_R1_H1_R1_H4_R1_H4_R1

-- Step oeis-a004642.R1.H1.R1.H4.R1.H4.R1.H2: contradictory hypotheses (list_parity)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a004642_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh0
  try clear v0
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh1
  omega
