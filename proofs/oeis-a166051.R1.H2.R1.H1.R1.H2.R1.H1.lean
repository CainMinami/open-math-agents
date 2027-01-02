import OMAReductions.R_oeis_a166051_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Among the 20 integers k in (465, 930] with k % 24 = 13, the Jacobi
hypotheses fail for 493, 517, 565, 637, 685, 733, 853 and 901.
Each of the other twelve has an explicit u at most 153 whose partial
sum of jacobiSym i k is negative.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a166051_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hmod _ h57 h711
  have hk : k = 469 ∨ k = 493 ∨ k = 517 ∨ k = 541 ∨ k = 565 ∨ k = 589 ∨ k = 613 ∨ k = 637 ∨ k = 661 ∨ k = 685 ∨ k = 709 ∨ k = 733 ∨ k = 757 ∨ k = 781 ∨ k = 805 ∨ k = 829 ∨ k = 853 ∨ k = 877 ∨ k = 901 ∨ k = 925 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨59, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 493 + jacobiSym 7 493)) h57)
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 517 + jacobiSym 7 517)) h57)
  · exact ⟨73, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 565 + jacobiSym 7 565)) h57)
  · exact ⟨74, by omega, by omega, by decide +kernel⟩
  · exact ⟨15, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 637 + jacobiSym 7 637)) h57)
  · exact ⟨103, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 685 + jacobiSym 7 685)) h57)
  · exact ⟨97, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 733 + jacobiSym 7 733)) h57)
  · exact ⟨43, by omega, by omega, by decide +kernel⟩
  · exact ⟨131, by omega, by omega, by decide +kernel⟩
  · exact ⟨153, by omega, by omega, by decide +kernel⟩
  · exact ⟨35, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 853 + jacobiSym 7 853)) h57)
  · exact ⟨15, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ 1 + jacobiSym 7 901 + jacobiSym 11 901)) h711)
  · exact ⟨23, by omega, by omega, by decide +kernel⟩
