import OMAReductions.R_oeis_a304119_R1

open OMA.S_oeis_a304119

private lemma step_iter_pow2 : ∀ (j k : ℕ), j ≤ k → step^[j] (2 ^ k) = 2 ^ (k - j)
  | 0, k, _ => by simp
  | j + 1, k, hjk => by
    have hprev : step^[j] (2 ^ k) = 2 ^ (k - j) := step_iter_pow2 j k (by omega)
    rw [Function.iterate_succ_apply', hprev]
    have hpos : 1 ≤ k - j := by omega
    rcases Nat.exists_eq_add_of_le hpos with ⟨m, hm⟩
    rw [hm, add_comm 1 m, pow_succ']
    unfold step
    have hev : (2 * 2 ^ m) % 2 = 0 := by omega
    rw [if_pos hev]
    have hsub : k - (j + 1) = m := by omega
    rw [hsub]
    omega

private lemma steps_pow2 (k : ℕ) : steps (2 ^ k) = k := by
  have hyes : step^[k] (2 ^ k) = 1 := by
    rw [step_iter_pow2 k k le_rfl, Nat.sub_self, pow_zero]
  unfold steps
  apply le_antisymm (Nat.sInf_le (s := {j | step^[j] (2 ^ k) = 1}) hyes)
  refine le_csInf ⟨k, hyes⟩ (fun j hj => ?_)
  by_contra hlt
  have hval := step_iter_pow2 j k (by omega)
  rw [hj] at hval
  have hge2 : 2 ^ 1 ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma ratio_pow2 (k : ℕ) : ratio (2 ^ k) = 1 := by
  have hex : ∃ j, step^[j] (2 ^ k) = 1 := ⟨k, by rw [step_iter_pow2 k k le_rfl, Nat.sub_self, pow_zero]⟩
  have hhalv : halv (2 ^ k) = (k : ℤ) := by
    unfold halv
    rw [if_pos hex, steps_pow2 k]
    have hfilt : (Finset.range k).filter (fun i => step^[i] (2 ^ k) % 2 = 0) = Finset.range k := by
      refine Finset.filter_eq_self.mpr (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [step_iter_pow2 i k (by omega)]
      have hpos : 1 ≤ k - i := by omega
      rcases Nat.exists_eq_add_of_le hpos with ⟨m, hm⟩
      rw [hm, add_comm 1 m, pow_succ']
      omega
    rw [hfilt, Finset.card_range]
  have htrip : trip (2 ^ k) = 0 := by
    unfold trip
    rw [if_pos hex, steps_pow2 k]
    have hfilt : (Finset.range k).filter (fun i => step^[i] (2 ^ k) % 2 = 1) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [step_iter_pow2 i k (by omega)]
      have hpos : 1 ≤ k - i := by omega
      rcases Nat.exists_eq_add_of_le hpos with ⟨m, hm⟩
      rw [hm, add_comm 1 m, pow_succ']
      omega
    rw [hfilt, Finset.card_empty, Nat.cast_zero]
  unfold ratio
  rw [htrip, hhalv, zpow_zero, mul_one, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (pow_ne_zero k (by norm_num))

private lemma steps3_eq : steps 3 = 7 := by
  have hyes : step^[7] 3 = 1 := by decide
  unfold steps
  apply le_antisymm (Nat.sInf_le (s := {j | step^[j] 3 = 1}) hyes)
  refine le_csInf ⟨7, hyes⟩ (fun j hj => ?_)
  by_contra hlt
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hj (by decide)

private lemma ratio3_eq : ratio 3 = 27 / 32 := by
  have hex : ∃ k, step^[k] 3 = 1 := ⟨7, by decide⟩
  have hh : halv 3 = 5 := by
    unfold halv; rw [if_pos hex, steps3_eq]
    have hc : ((Finset.range 7).filter (fun i => step^[i] 3 % 2 = 0)).card = 5 := by decide
    rw [hc]; norm_num
  have ht : trip 3 = 2 := by
    unfold trip; rw [if_pos hex, steps3_eq]
    have hc : ((Finset.range 7).filter (fun i => step^[i] 3 % 2 = 1)).card = 2 := by decide
    rw [hc]; norm_num
  unfold ratio
  rw [hh, ht]
  norm_num

theorem OMA.solution : OMA.R_oeis_a304119_R1.H1 := by
  refine ⟨ratio_pow2, fun n hn1 hn4 => ?_⟩
  have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have h := ratio_pow2 0; norm_num at h; rw [h]; exact ⟨by norm_num, le_rfl⟩
  · have h := ratio_pow2 1; norm_num at h; rw [h]; exact ⟨by norm_num, le_rfl⟩
  · rw [ratio3_eq]; exact ⟨by norm_num, by norm_num⟩
  · have h := ratio_pow2 2; norm_num at h; rw [h]; exact ⟨by norm_num, le_rfl⟩
