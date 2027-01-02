import OMAReductions.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a287116

/-!
For n = 32*t+9 with t from 19 to 37, n = 841 is 29 squared.
Every other value is 4*M - d with an explicit positive a, b.
-/

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hsq _ _
  obtain ⟨t, ht⟩ : ∃ t, n = 32 * t + 9 := ⟨n / 32, by omega⟩
  have ht1 : 19 ≤ t := by omega
  have ht2 : t ≤ 37 := by omega
  interval_cases t
  · have hn : n = 617 := by omega
    subst hn
    exact ⟨1, 5, 155, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 649 := by omega
    subst hn
    exact ⟨2, 21, 168, 23, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 681 := by omega
    subst hn
    exact ⟨3, 3, 171, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 713 := by omega
    subst hn
    exact ⟨1, 6, 180, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 745 := by omega
    subst hn
    exact ⟨1, 11, 187, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 777 := by omega
    subst hn
    exact ⟨1, 5, 195, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 809 := by omega
    subst hn
    exact ⟨1, 29, 203, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 841 := by omega
    subst hn
    exfalso
    apply hsq
    exact ⟨29, by decide⟩
  · have hn : n = 873 := by omega
    subst hn
    exact ⟨1, 20, 220, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 905 := by omega
    subst hn
    exact ⟨1, 6, 228, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 937 := by omega
    subst hn
    exact ⟨1, 5, 235, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 969 := by omega
    subst hn
    exact ⟨3, 3, 243, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1001 := by omega
    subst hn
    exact ⟨1, 6, 252, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1033 := by omega
    subst hn
    exact ⟨1, 13, 260, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1065 := by omega
    subst hn
    exact ⟨6, 9, 270, 15, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1097 := by omega
    subst hn
    exact ⟨1, 5, 275, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1129 := by omega
    subst hn
    exact ⟨3, 19, 285, 11, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1161 := by omega
    subst hn
    exact ⟨1, 14, 294, 15, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hn : n = 1193 := by omega
    subst hn
    exact ⟨1, 23, 299, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
