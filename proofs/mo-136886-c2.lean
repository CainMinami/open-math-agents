import OMAStatements.S_mo_136886_c2

open Filter Topology Real

namespace OMA.S_mo_136886_c2

private theorem scan_spec (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (n : ℕ) (hn : n ≠ 0) :
    ((scan ps n).1 = true ↔ ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ps) ∧
    (scan ps n).2.1 = ps.length ∧ 2 ^ (scan ps n).2.2 ≤ n := by
  induction ps generalizing n with
  | nil =>
    refine ⟨?_, rfl, ?_⟩
    · simp only [scan, decide_eq_true_eq]
      constructor
      · rintro rfl q hq h
        exact (hq.not_dvd_one h).elim
      · intro h
        by_contra hne
        obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
        exact List.not_mem_nil (h q hq hd)
    · simpa [scan] using Nat.one_le_iff_ne_zero.mpr hn
  | cons p ps ih =>
    have pp := hp p (by simp)
    have he := Nat.pow_padicValNat_mul_divMaxPow p n
    have hm : n.divMaxPow p ≠ 0 := by
      intro h
      rw [h, mul_zero] at he
      exact hn he.symm
    obtain ⟨hc, hl, hb⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hm
    simp only [scan, hc, hl, List.length_cons]
    refine ⟨?_, Nat.add_comm _ _, ?_⟩
    · constructor
      · intro h q hq hd
        rw [← he] at hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq pp).mp
            (hq.dvd_of_dvd_pow h1)))
        · exact List.mem_cons_of_mem _ (h q hq h2)
      · intro h q hq hd
        have hd' : q ∣ n := hd.trans ⟨p ^ padicValNat p n,
          (Nat.divMaxPow_mul_pow_padicValNat p n).symm⟩
        rcases List.mem_cons.mp (h q hq hd') with rfl | hm'
        · exact (Nat.not_dvd_divMaxPow pp.one_lt hn hd).elim
        · exact hm'
    · rw [pow_add]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left pp.two_le _) hb).trans_eq he

private theorem full_scan (z n : ℕ) (hn : 0 < n) :
    ((trial z n).1 = true ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z) ∧
    (trial z n).2.1 = Nat.primeCounting z ∧
    (trial z n).2.2 ≤ Nat.log 2 n := by
  obtain ⟨hc, hl, hb⟩ := scan_spec ((Nat.primesLE z).sort (· ≤ ·))
    (fun p h => Nat.prime_of_mem_primesLE (by simpa using h)) n hn.ne'
  refine ⟨hc.trans ?_, hl.trans ?_, Nat.le_log_of_pow_le (by decide) hb⟩
  · simp only [Finset.mem_sort, Nat.mem_primesLE]
    exact ⟨fun h p hp hd => (h p hp hd).1, fun h p hp hd => ⟨h p hp hd, hp⟩⟩
  · rw [Finset.length_sort, Nat.primesLE_card_eq_primeCounting]

private theorem density :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (log 4 + 1) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hN)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hN.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    hN.eventually (eventually_gt_atTop 0)] with n h hn
  rw [Nat.floor_natCast] at h
  rw [div_le_iff₀ hn, div_mul_eq_mul_div]
  exact h

private theorem lower :
    ∀ᶠ n : ℕ in atTop, (log 2 / 2) * n / log n ≤ (Nat.primeCounting n : ℝ) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop 1 hN)
  have hc : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  filter_upwards [h.eventually (gt_mem_nhds hc), hN.eventually (eventually_gt_atTop 1)]
    with n he hn
  change (1 : ℝ) < n at hn
  have h' := (div_lt_iff₀ (zero_lt_one.trans hn)).mp he
  refine le_trans ?_ (Chebyshev.pi_ge n)
  apply div_le_div_of_nonneg_right _ (log_pos hn).le
  linarith

private theorem log_scale :
    About (fun n => (Nat.primeCounting n : ℝ)) (fun n => n) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hP : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
    hN.comp Nat.tendsto_primeCounting
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hN
  have h1 : Tendsto (fun n : ℕ => log (log 2 / 2) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have h2 : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hlow := (h1.add (tendsto_const_nhds (x := (1 : ℝ)))).sub h2
  rw [zero_add, sub_zero] at hlow
  refine ⟨hP.eventually (eventually_gt_atTop 0),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [lower, hN.eventually (eventually_gt_atTop 1)] with n h hn
    change (1 : ℝ) < n at hn
    have hn' := zero_lt_one.trans hn
    have hl := log_pos hn
    have hc : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
    have hh := log_le_log (by positivity) h
    rw [log_div (by positivity) hl.ne', log_mul hc.ne' hn'.ne'] at hh
    have hd := div_le_div_of_nonneg_right hh hl.le
    rwa [sub_div, add_div, div_self hl.ne'] at hd
  · filter_upwards [density.eventually (gt_mem_nhds zero_lt_one),
      hN.eventually (eventually_gt_atTop 1), hP.eventually (eventually_gt_atTop 0)]
      with n h hn hp
    change (1 : ℝ) < n at hn
    have h' := (div_lt_one (zero_lt_one.trans hn)).mp h
    exact (div_le_one (log_pos hn)).mpr (log_le_log hp h'.le)

private theorem sqrt_scale :
    About (fun n => Real.sqrt (Nat.primeCounting n)) (fun n => Real.sqrt n) := by
  refine ⟨log_scale.1.mono fun n hn => Real.sqrt_pos.2 hn, ?_⟩
  simp only [log_sqrt (Nat.cast_nonneg _), div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact log_scale.2

private theorem change_scale {f g : ℕ → ℝ} (h : About f g)
    (z : ℕ → ℕ) (hz : Tendsto z atTop atTop) (T : ℕ → ℝ) :
    About T (fun x => g (z x)) ↔ About T (fun x => f (z x)) := by
  have hr : Tendsto (fun x => log (f (z x)) / log (g (z x))) atTop (𝓝 1) :=
    h.2.comp hz
  have hne := hr.eventually (lt_mem_nhds zero_lt_one)
  refine and_congr_right fun _ => ⟨fun ht => ?_, fun ht => ?_⟩
  · have hd := ht.div hr one_ne_zero
    rw [div_one] at hd
    refine hd.congr' ?_
    filter_upwards [hne] with x hx
    exact div_div_div_cancel_right₀ (div_ne_zero_iff.mp (ne_of_gt hx)).2 _ _
  · have hm := ht.mul hr
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [hne] with x hx
    exact div_mul_div_cancel₀ (div_ne_zero_iff.mp (ne_of_gt hx)).1

end OMA.S_mo_136886_c2

open OMA.S_mo_136886_c2

theorem OMA.solution : type_of% @OMA.S_mo_136886_c2.main := by
  refine ⟨full_scan, log_scale, sqrt_scale, density, ?_, ?_⟩
  · simpa only [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_zero] using density.sqrt
  · intro z hz T
    exact ⟨change_scale log_scale z hz T, change_scale sqrt_scale z hz T⟩
