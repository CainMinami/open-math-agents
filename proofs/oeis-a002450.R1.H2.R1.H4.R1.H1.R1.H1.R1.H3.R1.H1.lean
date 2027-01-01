import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1

-- Step oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1
-- Credit: @bobcy2015
-- The input is its own remainder, smaller than every listed residue.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n _ hi _ h
  simp only [Nat.mod_eq_of_lt (show n < 131072 by omega),
    List.mem_cons, List.not_mem_nil, or_false] at h
  omega
