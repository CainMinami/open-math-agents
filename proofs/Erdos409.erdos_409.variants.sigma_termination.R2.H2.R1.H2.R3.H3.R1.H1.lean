import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3_H3_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro x c p e hsmall hmono _ hf
  have hstep : x 0 < x 1 := hmono Nat.zero_lt_one
  obtain ⟨hc, _, hp, _, _, _, _, hx⟩ := hf 0
  have hc0 : 0 < c 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hpos : 0 < x 0 := by
    rw [hx]
    exact Nat.mul_pos hc0 (pow_pos hp.pos _)
  omega
