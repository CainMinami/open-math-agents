import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro q _ _ hodd h4 h8
  exfalso
  interval_cases q
  · exact h4 ((isPrimePow_nat_iff 27).2 ⟨3, 3, by decide, by decide, by decide⟩)
  · exact absurd hodd (by decide : ¬ Odd 8)
  · exact h8 ((by decide : Nat.Prime 71).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 10)
  · exact h4 ((by decide : Nat.Prime 43).isPrimePow)
