import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residues mod9 _ _
  rw [Nat.mod_eq_of_lt (by omega : n < 729)] at residues
  simp only [Finset.mem_insert, Finset.mem_singleton] at residues
  have h : n = 314 := by omega
  subst n
  exact ⟨15, by decide +kernel⟩
