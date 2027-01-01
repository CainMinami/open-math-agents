import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2
  intro x y m h5 h
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, rfl⟩ := h5
  push_cast at ha ⊢
  have hy : (y:ℤ) = x + 5 * c * a := by linarith
  rw [hy]
  exact ⟨x^4 * a + 10 * x^3 * c * a^2 + 50 * x^2 * c^2 * a^3 + 125 * x * c^3 * a^4 + 125 * c^4 * a^5, by ring⟩
