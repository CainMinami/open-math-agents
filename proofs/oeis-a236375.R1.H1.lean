import OMAReductions.R_oeis_a236375_R1

theorem OMA.solution : OMA.R_oeis_a236375_R1.H1 := by
  refine ⟨fun m hm0 hp => ?_, ?_, fun hunb => ?_⟩
  · by_contra hlt
    have hc : m = 1 ∨ m = 2 := by omega
    rcases hc with rfl | rfl <;> exact absurd hp (by decide)
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have ht : Nat.totient 3 = 2 := by decide
      rw [ht]; norm_num
    · have ht : Nat.totient 7 = 6 := by decide
      rw [ht]; norm_num
    · have ht : Nat.totient 12 = 4 := by decide
      rw [ht]; norm_num
    · have ht : Nat.totient 15 = 8 := by decide
      rw [ht]; norm_num
    · have ht : Nat.totient 18 = 6 := by decide
      rw [ht]; norm_num
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨m, hgt, hp⟩ := hunb (max N 18) (le_max_right N 18)
    exact ⟨m, ⟨by omega, hp⟩, by omega⟩
