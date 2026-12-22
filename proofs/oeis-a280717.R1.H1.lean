import OMAReductions.R_oeis_a280717_R1

open OMA.S_oeis_a280717

theorem OMA.solution : OMA.R_oeis_a280717_R1.H1 := by
  have ha1 : a 1 = 3 := rfl
  have ha2 : a 2 = 7 := by decide
  have ha3 : a 3 = 43 := by decide
  refine ⟨⟨ha1, ha2, ha3⟩, fun n hn1 hn3 => ?_⟩
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [ha1]; exact ⟨1, by omega, by omega, by unfold P; norm_num⟩
  · rw [ha2]; exact ⟨1, by omega, by omega, by unfold P; norm_num⟩
  · rw [ha3]; exact ⟨4, by omega, by omega, by unfold P; norm_num⟩
