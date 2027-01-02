import OMAReductions.R_oeis_a365368_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residue excluded
  have cases : n = 334 ∨ n = 415 ∨ n = 496 ∨ n = 577 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact (excluded (by decide +kernel)).elim
  · exact ⟨17, by decide, 2452255, by decide +kernel, by decide⟩
  · exact (excluded (by decide +kernel)).elim
  · exact (excluded (by decide +kernel)).elim
