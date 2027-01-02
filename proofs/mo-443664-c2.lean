import OMAStatements.S_mo_443664_c2
open OMA.S_mo_443664_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_443664_c2.main := by
  intro G _ _ M
  rw [mem_extremePoints_iff_left]
  refine and_congr_right fun hM => ?_
  constructor
  · intro he D hd hz
    have near : ∀ᶠ t : ℝ in 𝓝 0, M + t • D ∈ poly G := by
      have pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Cell G,
          0 ≤ (entry j M).re + t * (entry j D).re := by
        rw [Filter.eventually_all]
        intro j
        by_cases h : entry j M = 0
        · simp [h, (hz j).2 h]
        have hp : 0 < (entry j M).re :=
          lt_of_le_of_ne (hM.2 j).2 fun e =>
            h (Complex.ext e.symm (hM.2 j).1)
        have hc : Continuous (fun t : ℝ => (entry j M).re + t * (entry j D).re) :=
          by fun_prop
        have ht0 : 0 < (entry j M).re + (0 : ℝ) * (entry j D).re := by simpa using hp
        exact (hc.continuousAt.eventually (Ioi_mem_nhds ht0)).mono
          fun _ ht => le_of_lt ht
      filter_upwards [pos] with t ht
      constructor
      · intro i
        simp [(hM.1 i).1, (hM.1 i).2, (hd i).1, (hd i).2]
      · intro j
        simpa [Complex.smul_re, Complex.smul_im, (hM.2 j).1, (hz j).1] using ht j
    have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    obtain ⟨t, ⟨ht, hn⟩, hne⟩ :=
      ((near.and (neg.eventually near)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0) |>.and self_mem_nhdsWithin).exists
    have eq := he _ ht _ hn ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
    exact (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left hne
  · intro hk X hx Y hy hs
    obtain ⟨a,b,ha,hb,_,he⟩ := hs
    apply sub_eq_zero.mp
    apply hk
    · intro i
      simp [(hx.1 i).1, (hx.1 i).2, (hM.1 i).1, (hM.1 i).2]
    intro j
    refine ⟨by simp [(hx.2 j).1, (hM.2 j).1], ?_⟩
    intro hj
    have e := congrArg (fun N => (entry j N).re) he
    simp only [map_add, map_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, hj, Complex.zero_re] at e
    simp [hj]
    exact le_antisymm (le_of_not_gt fun hp => by
      linarith only [e, mul_pos ha hp, mul_nonneg hb.le (hy.2 j).2]) (hx.2 j).2
