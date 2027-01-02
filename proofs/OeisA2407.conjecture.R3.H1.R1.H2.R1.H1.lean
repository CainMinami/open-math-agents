import OMAReductions.R_OeisA2407_conjecture_R3_H1_R1_H2_R1

-- B = 600 and k = 601: 3*k*(k+1)+1 = 1085407 is prime, so its least prime factor is itself.

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro N hlo hhi
  refine ⟨600, by omega, 601, by simp, ?_⟩
  rw [show 3 * 601 * (601 + 1) + 1 = 1085407 from by norm_num,
      Nat.Prime.minFac_eq (show Nat.Prime 1085407 by norm_num)]
  norm_num
