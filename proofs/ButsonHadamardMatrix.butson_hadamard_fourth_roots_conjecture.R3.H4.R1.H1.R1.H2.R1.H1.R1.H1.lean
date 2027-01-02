import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1_H1_R1_H2_R1_H1_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m he _ _ _ ho
  exact (Nat.not_even_iff_odd.mpr ho (Nat.even_iff.mpr he)).elim
