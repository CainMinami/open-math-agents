import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @sashaMSU

open OMA.S_oeis_a087707

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn h _ _ _
  rw [Nat.mod_eq_of_lt (by omega : n < 729)] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨15, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
