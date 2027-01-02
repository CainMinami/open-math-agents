import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- The bound n ≤ 151 makes n its own remainder.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi _ h _
  simp [Nat.mod_eq_of_lt (show n < 16384 by omega)] at h
  have possible : n = 91 ∨ n = 103 ∨ n = 111 ∨ n = 127 := by omega
  rcases possible with rfl | rfl | rfl | rfl
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨50, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
