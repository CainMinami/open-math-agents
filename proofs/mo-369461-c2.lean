import OMAStatements.S_mo_369461_c2

open Filter Topology OMA.S_mo_369461_c2

theorem OMA.solution : type_of% @OMA.S_mo_369461_c2.main := by
  constructor
  · refine ⟨fun t e => t * min e 0, fun e => Real.exp (-e), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      refine ⟨zero_mul _, fun t => ?_⟩
      simpa using (hasDerivAt_id' t).mul_const (min e 0)
    · fun_prop
    · fun_prop
    · exact fun e => (Real.exp_pos _).le
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by norm_num⟩
    · rintro ⟨x, hx, hmin⟩
      have hx' : 0 ≤ x := by simpa [min_eq_right_iff] using hx
      have hy : 1 * min (x + 1) 0 = (0 : ℝ) := by
        rw [min_eq_right (by linarith : (0 : ℝ) ≤ x + 1), mul_zero]
      have h : Real.exp (-x) ≤ Real.exp (-(x+1)) := hmin (a := x+1) hy
      rw [Real.exp_le_exp] at h
      linarith
  intro E inst ne n path b cost _hzero hend hc hn hcompact P endpt
  have lower (k : ℕ) (e : E) : cost e ≤ P k e := by
    dsimp [P, penalty]
    exact le_add_of_nonneg_right (by positivity)
  constructor
  · have existsMin (k : ℕ) : ∃ x, IsMinOn (P k) Set.univ x := by
      let a : E := Classical.choice ne
      have hp : Continuous (P k) := by
        change Continuous (fun e => cost e + (k : ℝ) * ‖endpt e - b‖ ^ 2)
        exact hc.add (continuous_const.mul ((hend.sub continuous_const).norm.pow 2))
      obtain ⟨x, _, hx⟩ := (hcompact (P k a)).exists_isMinOn ⟨a, lower k a⟩ hp.continuousOn
      refine ⟨x, ?_⟩
      intro e _
      by_cases he : cost e ≤ P k a
      · exact hx he
      · exact (show P k x ≤ P k a from hx (lower k a)).trans
          ((le_of_not_ge he).trans (lower k e))
    exact Classical.axiomOfChoice existsMin
  intro q hq
  let v := fun k => P k (q k)
  have bound (e : E) (he : endpt e = b) (k : ℕ) : v k ≤ cost e := by
    calc
      v k ≤ P k e := hq k (Set.mem_univ e)
      _ = cost e := by
        change cost e + (k : ℝ) * ‖endpt e - b‖ ^ 2 = _
        simp [he]
  have mono : Monotone v := by
    intro i j hij
    calc
      v i ≤ P i (q j) := hq i (Set.mem_univ _)
      _ ≤ v j := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (sq_nonneg _))
  rcases tendsto_atTop_of_monotone mono with h | ⟨L, hL⟩
  · left
    refine ⟨?_, h⟩
    rintro ⟨e, he⟩
    obtain ⟨k, hk⟩ := (h.eventually (eventually_gt_atTop (cost e))).exists
    exact (not_lt_of_ge (bound e he k)) hk
  right
  have hv (k : ℕ) : v k ≤ L :=
    ge_of_tendsto hL ((eventually_ge_atTop k).mono fun _ hi => mono hi)
  have hcq (k : ℕ) : cost (q k) ≤ L := (lower k _).trans (hv k)
  have ht : Tendsto (endpt ∘ q) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (L / ε ^ 2)
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [Function.comp_apply, dist_eq_norm]
    by_contra! hbad
    have hlt : L < (k : ℝ) * ε ^ 2 :=
      (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp (hN.trans_le (Nat.cast_le.mpr hk))
    exact (not_lt_of_ge (hv k)) (hlt.trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hbad 2)
        (Nat.cast_nonneg k)).trans (le_add_of_nonneg_left (hn (q k)))))
  obtain ⟨x, hx, φ, hφ, htφ⟩ := (hcompact L).tendsto_subseq (x := q) hcq
  have hxb : endpt x = b := tendsto_nhds_unique
    (hend.continuousAt.tendsto.comp htφ) (ht.comp hφ.tendsto_atTop)
  have optimal (e : E) (he : endpt e = b) : L ≤ cost e :=
    le_of_tendsto hL (Eventually.of_forall (bound e he))
  have heq : L = cost x := le_antisymm (optimal x hxb) hx
  refine ⟨x, hxb, ?_, ⟨φ, hφ, htφ⟩, ht, heq ▸ hL⟩
  intro e he
  exact heq.ge.trans (optimal e he)
