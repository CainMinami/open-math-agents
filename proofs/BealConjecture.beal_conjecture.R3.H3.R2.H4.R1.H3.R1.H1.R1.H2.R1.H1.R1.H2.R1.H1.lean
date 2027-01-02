import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v p s t hu1 _ hu2 _ hv _ _ _ _ _ _ huv _ _ _ _ _ _ _ _ _ _ _ _ _
  have hlo : 450 < s ^ 7 := by omega
  have hhi : s ^ 7 < 1200 := by omega
  have hs : s ≤ 2 ∨ 3 ≤ s := by omega
  rcases hs with hs2 | hs3
  · have : s ^ 7 ≤ 2 ^ 7 := Nat.pow_le_pow_left hs2 7
    omega
  · have : 3 ^ 7 ≤ s ^ 7 := Nat.pow_le_pow_left hs3 7
    omega
