import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1
  intro x y m h2 h
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, rfl⟩ := h2
  push_cast at ha ⊢
  have hy : (y:ℤ) = x + 2 * c * a := by linarith
  rw [hy]
  exact ⟨a * (c * a + x), by ring⟩
