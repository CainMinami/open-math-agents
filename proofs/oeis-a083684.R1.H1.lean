import OMAReductions.R_oeis_a083684_R1

open OMA.S_oeis_a083684

private lemma p1_eq : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (3 : ℕ).Prime)

private lemma p0_eq : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (2 : ℕ).Prime)

private lemma not_inSeq0 : ¬ InSeq 0 := fun ⟨h, _⟩ => by omega

private lemma not_inSeq1 : ¬ InSeq 1 := by
  rintro ⟨_, hall⟩
  have hlt : 0 < 1 * Nat.nth Nat.Prime (1 - 1) := by simp [p0_eq]
  exact hall 0 hlt (by unfold fp; norm_num)

private lemma not_inSeq2 : ¬ InSeq 2 := by
  rintro ⟨_, hall⟩
  have hlt : 2 < 2 * Nat.nth Nat.Prime (2 - 1) := by simp [p1_eq]
  have hfp : fp 2 2 = 223 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, fp, p1_eq]
    change cat (cat 2 2) 3 = 223
    decide
  have hnp := hall 2 hlt
  rw [hfp] at hnp
  exact hnp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a083684_R1.H1 := by
  refine ⟨not_inSeq0, not_inSeq1, not_inSeq2, fun k hle hk => ?_⟩
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact absurd hk not_inSeq0
  · exact absurd hk not_inSeq1
  · exact absurd hk not_inSeq2
  · rfl
