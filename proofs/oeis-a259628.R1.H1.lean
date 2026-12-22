import OMAReductions.R_oeis_a259628_R1

open OMA.S_oeis_a259628

private lemma pr4_eq : pr 4 = 7 := by
  unfold pr
  have hc : ((Finset.range 7).filter Nat.Prime).card = 4 - 1 := by decide
  rw [← hc, ← Nat.count_eq_card_filter_range, Nat.nth_count (by norm_num)]

private lemma dvd6_of_conds (m : ℕ) (hm0 : 0 < m)
    (hm1 : (m - 1).Prime) (hm2 : (m + 1).Prime) (hpr2 : (pr m + 2).Prime) : 6 ∣ m := by
  by_cases hlt6 : m < 6
  · have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · norm_num at hm1
    · norm_num at hm1
    · norm_num at hm2
    · rw [pr4_eq] at hpr2; norm_num at hpr2
    · norm_num at hm1
  · have hodd : (m - 1) % 2 = 1 := hm1.eq_two_or_odd.resolve_left (by omega)
    have hnot3_1 : ¬ (3 ∣ m - 1) := fun hd => by
      rcases hm1.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hnot3_2 : ¬ (3 ∣ m + 1) := fun hd => by
      rcases hm2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hrem3 : m % 3 = 0 := by
      by_contra hne
      have hc : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hc with h | h
      · exact hnot3_1 ⟨(m - 1) / 3, by omega⟩
      · exact hnot3_2 ⟨(m + 1) / 3, by omega⟩
    exact ⟨m / 6, by omega⟩

theorem OMA.solution : OMA.R_oeis_a259628_R1.H1 := by
  refine ⟨dvd6_of_conds, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  obtain ⟨k, hgt, h1, h2, h3, h4, h5, h6, h7⟩ := hunb (max N 1) (Nat.le_max_right N 1)
  have hNk : N < k := lt_of_le_of_lt (Nat.le_max_left N 1) hgt
  exact ⟨6 * k, ⟨by omega, h1, h2, h3, h4, h5, h6, h7⟩, by omega⟩
