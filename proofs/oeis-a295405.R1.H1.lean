import OMAReductions.R_oeis_a295405_R1

open OMA.S_oeis_a295405

private lemma odd_zero (k : ℕ) (hk1 : 1 ≤ k) : a (2 * k + 1) = 0 := by
  unfold a
  refine if_neg (fun hp => ?_)
  have hd2 : 2 ∣ (2 * k + 1) ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 2 hd2 with h | h <;> nlinarith

theorem OMA.solution : OMA.R_oeis_a295405_R1.H1 := by
  refine ⟨odd_zero, ⟨by unfold a; norm_num, by unfold a; norm_num, by unfold a; norm_num,
    by unfold a; norm_num, by unfold a; norm_num⟩,
    fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  obtain ⟨k, hgt, ha⟩ := hunb (max N 6) (Nat.le_max_right N 6)
  have hNk : N < k := lt_of_le_of_lt (Nat.le_max_left N 6) hgt
  exact ⟨2 * k, ha, by omega⟩
