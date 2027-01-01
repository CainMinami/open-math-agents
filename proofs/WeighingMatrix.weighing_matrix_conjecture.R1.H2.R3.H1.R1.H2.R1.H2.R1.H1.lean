import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro q _ _ hodd h4 h8
  exfalso
  interval_cases q
  · exact absurd hodd (by decide : ¬ Odd 12)
  · exact h8 ((by decide : Nat.Prime 103).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 14)
  · exact h4 ((by decide : Nat.Prime 59).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 16)
  · exact h4 ((by decide : Nat.Prime 67).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 18)
  · exact h8 ((by decide : Nat.Prime 151).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 20)
  · exact h4 ((by decide : Nat.Prime 83).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 22)
