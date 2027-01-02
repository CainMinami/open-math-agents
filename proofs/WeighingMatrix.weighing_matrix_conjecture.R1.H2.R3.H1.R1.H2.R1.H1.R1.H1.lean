import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro q _ _ hodd h4 _
  exfalso
  interval_cases q
  · exact absurd hodd (by decide : ¬ Odd 2)
  · exact h4 ((by decide : Nat.Prime 11).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 4)
  · exact h4 ((by decide : Nat.Prime 19).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 6)
