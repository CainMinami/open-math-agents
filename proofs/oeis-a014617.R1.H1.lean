import OMAReductions.R_oeis_a014617_R1

open Classical
open OMA.S_oeis_a014617

private instance decComp : DecidablePred IsComposite := fun x => by
  unfold IsComposite; infer_instance

private lemma p_first4 :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧
    Nat.nth Nat.Prime 2 = 5 ∧ Nat.nth Nat.Prime 3 = 7 := by
  have c0 : Nat.count Nat.Prime 2 = 0 := by decide
  have c1 : Nat.count Nat.Prime 3 = 1 := by decide
  have c2 : Nat.count Nat.Prime 5 = 2 := by decide
  have c3 : Nat.count Nat.Prime 7 = 3 := by decide
  exact ⟨by rw [← c0]; exact Nat.nth_count (by norm_num),
    by rw [← c1]; exact Nat.nth_count (by norm_num),
    by rw [← c2]; exact Nat.nth_count (by norm_num),
    by rw [← c3]; exact Nat.nth_count (by norm_num)⟩

private lemma comp_first4 :
    Nat.nth IsComposite 0 = 4 ∧ Nat.nth IsComposite 1 = 6 ∧
    Nat.nth IsComposite 2 = 8 ∧ Nat.nth IsComposite 3 = 9 := by
  have c0 : @Nat.count IsComposite decComp 4 = 0 := by decide
  have c1 : @Nat.count IsComposite decComp 6 = 1 := by decide
  have c2 : @Nat.count IsComposite decComp 8 = 2 := by decide
  have c3 : @Nat.count IsComposite decComp 9 = 3 := by decide
  have h0 := @Nat.nth_count IsComposite decComp 4 (by decide); rw [c0] at h0
  have h1 := @Nat.nth_count IsComposite decComp 6 (by decide); rw [c1] at h1
  have h2 := @Nat.nth_count IsComposite decComp 8 (by decide); rw [c2] at h2
  have h3 := @Nat.nth_count IsComposite decComp 9 (by decide); rw [c3] at h3
  exact ⟨h0, h1, h2, h3⟩

theorem OMA.solution : OMA.R_oeis_a014617_R1.H1 := by
  obtain ⟨p0, p1, p2, p3⟩ := p_first4
  obtain ⟨c0, c1, c2, c3⟩ := comp_first4
  refine ⟨fun m hm1 hall => ?_, fun k hk4 => ?_, fun hunb => ?_⟩
  · by_contra hlt
    have hk0 := hall 0 (by omega)
    have hc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · simp only [Nat.reduceSub, p0, c0] at hk0; exact hk0 (by norm_num)
    · simp only [Nat.reduceSub, p0, c1] at hk0; exact hk0 (by norm_num)
    · simp only [Nat.reduceSub, p0, c2] at hk0; exact hk0 (by norm_num)
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [Nat.reduceSub, p0, c3]; norm_num
    · simp only [Nat.reduceSub, p1, c2]; norm_num
    · simp only [Nat.reduceSub, p2, c1]; norm_num
    · simp only [Nat.reduceSub, p3, c0]; norm_num
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨m, hgt, hall⟩ := hunb (max N 4) (le_max_right N 4)
    exact ⟨m, ⟨by omega, hall⟩, by omega⟩
