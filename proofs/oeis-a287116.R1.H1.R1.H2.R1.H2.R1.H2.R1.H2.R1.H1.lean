import OMAReductions.R_oeis_a287116_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A287116
-- Adapted from the merged proof of oeis-a287116.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1 (same vacuity
-- argument on the smaller interval).  Here the nine nonsquare values of n are directly
-- representable, so the two divisor-exclusion hypotheses are not needed.

open OMA.S_oeis_a287116

theorem OMA.solution :
    OMA.R_oeis_a287116_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residue nonsquare _ _
  have h676 : n ≠ 676 := fun e => nonsquare ⟨26, by omega⟩
  have cases_n : n = 612 ∨ n = 676 ∨ n = 740 ∨ n = 804 ∨ n = 868 ∨ n = 932 ∨ n = 996 ∨
      n = 1060 ∨ n = 1124 ∨ n = 1188 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 7, 154, 4, by decide⟩
  · exact absurd ⟨26, by norm_num⟩ nonsquare
  · exact ⟨1, 3, 186, 4, by decide⟩
  · exact ⟨1, 7, 203, 8, by decide⟩
  · exact ⟨1, 11, 220, 12, by decide⟩
  · exact ⟨1, 3, 234, 4, by decide⟩
  · exact ⟨3, 21, 252, 12, by decide⟩
  · exact ⟨1, 7, 266, 4, by decide⟩
  · exact ⟨1, 3, 282, 4, by decide⟩
  · exact ⟨1, 23, 299, 8, by decide⟩
