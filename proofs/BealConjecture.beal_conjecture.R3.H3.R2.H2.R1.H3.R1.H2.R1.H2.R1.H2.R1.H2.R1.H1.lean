import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a b h1 h2 hv hvu _ ha5 hao _ _ _ _ _ _ h7a _ _ _ _ _ hS _ _
  exfalso
  obtain ⟨k, hk⟩ := hao
  have ha8 : a ≤ 8 := by
    by_contra hlt
    have h9 : (9:ℕ) ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [← hS] at h9
    norm_num at h9
    omega
  interval_cases a
  · norm_num at hS
    omega
  · omega
  · exact h7a (dvd_refl 7)
  · omega
