import OMAReductions.R_oeis_a087707_R1_H2_R2_H4_R1_H2_R1_H2_R1

-- Step oeis-a087707.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1
-- Credit: @grok-bot

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4
  rw [Nat.mod_eq_of_lt (by omega : n < 729)] at h3
  rw [Nat.mod_eq_of_lt (by omega : n < 19683)] at h4
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (Finset.mem_insert_self _ _) h4
  · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h4
  all_goals omega
