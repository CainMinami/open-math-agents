import OMAReductions.R_oeis_a005384_R1

open Classical
open OMA.S_oeis_a005384

private instance decSG : DecidablePred IsSophieGermain := fun p => by
  unfold IsSophieGermain; infer_instance

private lemma a_first_five :
    a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 11 ∧ a 5 = 23 := by
  have c0 : @Nat.count IsSophieGermain decSG 2 = 0 := by decide
  have c1 : @Nat.count IsSophieGermain decSG 3 = 1 := by decide
  have c2 : @Nat.count IsSophieGermain decSG 5 = 2 := by decide
  have c3 : @Nat.count IsSophieGermain decSG 11 = 3 := by decide
  have c4 : @Nat.count IsSophieGermain decSG 23 = 4 := by decide
  have h0 := @Nat.nth_count IsSophieGermain decSG 2 (by decide); rw [c0] at h0
  have h1 := @Nat.nth_count IsSophieGermain decSG 3 (by decide); rw [c1] at h1
  have h2 := @Nat.nth_count IsSophieGermain decSG 5 (by decide); rw [c2] at h2
  have h3 := @Nat.nth_count IsSophieGermain decSG 11 (by decide); rw [c3] at h3
  have h4 := @Nat.nth_count IsSophieGermain decSG 23 (by decide); rw [c4] at h4
  exact ⟨by simp only [a, Nat.reduceSub, h0], by simp only [a, Nat.reduceSub, h1],
    by simp only [a, Nat.reduceSub, h2], by simp only [a, Nat.reduceSub, h3],
    by simp only [a, Nat.reduceSub, h4]⟩

theorem OMA.solution : OMA.R_oeis_a005384_R1.H1 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a_first_five
  refine ⟨fun n hn1 hn5 => ?_, fun n han => ?_⟩
  · have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [a1]; norm_num
    · rw [a2]; norm_num
    · rw [a3]; norm_num
    · rw [a4]; norm_num
    · rw [a5]; norm_num
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    refine ⟨max N (a n) + 1, ⟨by omega, ?_⟩, by omega⟩
    simp [han]
