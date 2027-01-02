import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

-- Credit: @jmillertasirio
-- The bound n ≤ 602 makes n its own remainder.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ h _
  simp [Nat.mod_eq_of_lt (show n < 16384 by omega)] at h
  have possible : n = 359 := by omega
  rcases possible with rfl
  · exact ⟨26, by decide +kernel⟩
