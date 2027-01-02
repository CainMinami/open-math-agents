import OMAReductions.R_oeis_a007770_R1

open OMA.S_oeis_a007770

private def cycleSet : Finset ℕ := {4, 16, 37, 58, 89, 145, 42, 20}

private lemma cycle_step : ∀ x ∈ cycleSet, sumSqDigits x ∈ cycleSet := by decide

private lemma cycle_iter : ∀ k : ℕ, ∀ x ∈ cycleSet, sumSqDigits^[k] x ∈ cycleSet
  | 0, x, hx => hx
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    exact cycle_iter k (sumSqDigits x) (cycle_step x hx)

private lemma iter_one : ∀ m : ℕ, sumSqDigits^[m] 1 = 1
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply]
    have hs1 : sumSqDigits 1 = 1 := by decide
    rw [hs1]
    exact iter_one m

private lemma not_happy_of_enter_cycle {n r : ℕ} (hmem : sumSqDigits^[r] n ∈ cycleSet) :
    ¬ IsHappy n := by
  rintro ⟨_, k, hk⟩
  by_cases hkr : k < r
  · have hstep : sumSqDigits^[r - k] 1 = sumSqDigits^[r] n := by
      rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hkr)]
    rw [iter_one (r - k)] at hstep
    rw [← hstep] at hmem
    exact absurd hmem (by decide)
  · have hstep : sumSqDigits^[k - r] (sumSqDigits^[r] n) = 1 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact hk
    have hc := cycle_iter (k - r) (sumSqDigits^[r] n) hmem
    rw [hstep] at hc
    exact absurd hc (by decide)

theorem OMA.solution : OMA.R_oeis_a007770_R1.H1 := by
  refine ⟨fun p hp hh => ?_, ?_, fun hunb => ?_⟩
  · by_contra hlt
    have hp2 : 2 ≤ p := hp.two_le
    have hc : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact not_happy_of_enter_cycle (r := 1) (by decide) hh
    · exact not_happy_of_enter_cycle (r := 5) (by decide) hh
    · norm_num at hp
    · exact not_happy_of_enter_cycle (r := 4) (by decide) hh
    · norm_num at hp
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by omega, 5, by decide⟩
    · exact ⟨by norm_num, by omega, 2, by decide⟩
    · exact ⟨by norm_num, by omega, 4, by decide⟩
    · exact ⟨by norm_num, by omega, 3, by decide⟩
    · exact ⟨by norm_num, by omega, 2, by decide⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨p, hgt, hp, hh⟩ := hunb (max N 31) (le_max_right N 31)
    exact ⟨p, ⟨hp, hh⟩, by omega⟩
