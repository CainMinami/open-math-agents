import OMAReductions.R_oeis_a066774_R1

open Classical
open OMA.S_oeis_a066774

private instance decTerm : DecidablePred IsTerm := fun m => by
  unfold IsTerm; infer_instance

private lemma a_first5 :
    a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 15 ∧ a 4 = 19 ∧ a 5 = 21 := by
  have c0 : @Nat.count IsTerm decTerm 4 = 0 := by decide
  have c1 : @Nat.count IsTerm decTerm 13 = 1 := by decide
  have c2 : @Nat.count IsTerm decTerm 15 = 2 := by decide
  have c3 : @Nat.count IsTerm decTerm 19 = 3 := by decide
  have c4 : @Nat.count IsTerm decTerm 21 = 4 := by decide
  have h0 := @Nat.nth_count IsTerm decTerm 4 (by decide); rw [c0] at h0
  have h1 := @Nat.nth_count IsTerm decTerm 13 (by decide); rw [c1] at h1
  have h2 := @Nat.nth_count IsTerm decTerm 15 (by decide); rw [c2] at h2
  have h3 := @Nat.nth_count IsTerm decTerm 19 (by decide); rw [c3] at h3
  have h4 := @Nat.nth_count IsTerm decTerm 21 (by decide); rw [c4] at h4
  exact ⟨by simp only [a, Nat.reduceSub, h0], by simp only [a, Nat.reduceSub, h1],
    by simp only [a, Nat.reduceSub, h2], by simp only [a, Nat.reduceSub, h3],
    by simp only [a, Nat.reduceSub, h4]⟩

theorem OMA.solution : OMA.R_oeis_a066774_R1.H1 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a_first5
  refine ⟨⟨a1, a2, a3, a4, a5⟩, ⟨by rw [a1, a2]; omega, by rw [a2, a3], by rw [a4, a5]⟩,
    fun hunb => ?_⟩
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨k, hgt, heq⟩ := hunb (max N 4) (le_max_right N 4)
  exact ⟨k, ⟨by omega, heq⟩, by omega⟩
