import OMAReductions.R_oeis_a365368_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residue excluded
  have cases : n = 332 ∨ n = 413 ∨ n = 494 ∨ n = 575 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact (excluded (by decide +kernel)).elim
  · exact (excluded (by decide +kernel)).elim
  · exact ⟨9, by decide, 49020, by decide +kernel, by decide⟩
  · exact (excluded (by decide +kernel)).elim
