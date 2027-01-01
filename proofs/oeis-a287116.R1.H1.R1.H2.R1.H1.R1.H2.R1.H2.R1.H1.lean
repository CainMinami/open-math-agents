import OMAReductions.R_oeis_a287116_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
In this interval the class 4 modulo 64 contains two squares and seven
other integers. Direct witnesses for those seven avoid both divisor tests.
-/
-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residue nonsquare _ _
  have choices : n = 644 ∨ n = 708 ∨ n = 772 ∨ n = 836 ∨ n = 900 ∨
      n = 964 ∨ n = 1028 ∨ n = 1092 ∨ n = 1156 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 167, 167, 24, by decide⟩
  · exact ⟨2, 10, 180, 12, by decide⟩
  · exact ⟨1, 99, 198, 20, by decide⟩
  · exact ⟨1, 215, 215, 24, by decide⟩
  · exact (nonsquare ⟨30, rfl⟩).elim
  · exact ⟨1, 263, 263, 88, by decide⟩
  · exact ⟨1, 263, 263, 24, by decide⟩
  · exact ⟨1, 139, 278, 20, by decide⟩
  · exact (nonsquare ⟨34, rfl⟩).elim
