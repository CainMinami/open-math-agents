import OMAStatements.S_mo_382398_c2

open Filter Topology Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_382398_c2.main := by
  intro K hK hp hd _hm hmass
  let M := fun t : ℝ => ∫ s in (0 : ℝ)..t, K s
  let x := fun t : ℝ => 1 - M t
  have hcM : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (integral_hasDerivAt_right (hK.intervalIntegrable 0 t)
      (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt).continuousAt
  have hx : Continuous x := continuous_const.sub hcM
  have x0 : x 0 = 1 := by simp [x, M]
  have xa : StrictAntiOn x (Ici 0) := by
    intro a ha b _ hab
    have h : 0 < ∫ s in a..b, K s := by
      apply integral_pos hab
      · exact hK.continuousOn
      · intro s hs
        exact (hp s (le_trans ha hs.1.le)).le
      · exact ⟨a, left_mem_Icc.mpr hab.le, hp a ha⟩
    have e := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hK.intervalIntegrable 0 a)
      (hK.intervalIntegrable a b)
    dsimp [x, M]
    linarith
  have xt : Tendsto x atTop atBot := by
    apply tendsto_atBot.2
    intro r
    filter_upwards [hmass.eventually (eventually_ge_atTop (1-r))] with t ht
    change 1 - M t ≤ r
    change 1 - r ≤ M t at ht
    linarith
  let f := fun t s : ℝ => K (t-s) * (x s)^3
  have cf : Continuous (fun p : ℝ × ℝ => f p.1 p.2) :=
    (hK.comp (continuous_fst.sub continuous_snd)).mul ((hx.comp continuous_snd).pow 3)
  have cfs (t : ℝ) : Continuous (f t) := cf.comp (continuous_const.prodMk continuous_id)
  let y := fun t : ℝ => 1 + ∫ s in (0 : ℝ)..t, f t s
  have hy : Continuous y := by
    unfold y
    apply continuous_const.add
    exact continuous_parametric_intervalIntegral_of_continuous (f := f) cf continuous_id
  have y0 : y 0 = 1 := by simp [y]
  have mass (t : ℝ) : (∫ s in (0 : ℝ)..t, K (t-s)) = M t := by
    simp [M, integral_comp_sub_left]
  obtain ⟨a, ha, hax⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (xt.eventually (eventually_le_atBot (-1)))).exists
  have cube : StrictMono (fun u : ℝ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have yt : Tendsto y atTop atBot := by
    apply tendsto_atBot.2
    intro r
    filter_upwards [eventually_ge_atTop a,
      hmass.eventually (eventually_ge_atTop (1 + a * (2*K 0) - r))] with t ht hmt
    let g := fun s => K (t-s)
    have cg : Continuous g := hK.comp (continuous_const.sub continuous_id)
    let w := fun s => f t s + g s
    have cw : Continuous w := (cfs t).add cg
    have first : (∫ s in (0 : ℝ)..a, w s) ≤ a * (2*K 0) := by
      have e := integral_mono_on (μ := MeasureTheory.volume) ha.le (cw.intervalIntegrable 0 a)
        ((continuous_const (y := 2*K 0)).intervalIntegrable 0 a) (by
          intro s hs
          have u := xa.antitoneOn (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show s ∈ Ici (0 : ℝ) from hs.1) hs.1
          rw [x0] at u
          have v : (x s)^3 ≤ 1 := by simpa using cube.monotone u
          have q := sub_nonneg.mpr (hs.2.trans ht)
          have z := hd (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) q q
          dsimp [w, f, g]
          nlinarith [mul_le_mul_of_nonneg_left v (hp _ q).le])
      simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using e
    have last : (∫ s in a..t, w s) ≤ 0 := by
      have e := integral_mono_on (μ := MeasureTheory.volume) ht (cw.intervalIntegrable a t)
        ((continuous_const (y := (0 : ℝ))).intervalIntegrable a t) (by
          intro s hs
          have u : x s ≤ -1 := (xa.antitoneOn ha.le (ha.le.trans hs.1) hs.1).trans hax
          have v : (x s)^3 ≤ -1 := (cube.monotone u).trans (by norm_num)
          dsimp [w, f, g]
          nlinarith [mul_le_mul_of_nonneg_left v (hp _ (sub_nonneg.mpr hs.2)).le])
      simpa using e
    have e := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (cw.intervalIntegrable 0 a)
      (cw.intervalIntegrable a t)
    have ew : (∫ s in (0 : ℝ)..t, w s) = (∫ s in (0 : ℝ)..t, f t s) + M t := by
      unfold w
      rw [integral_add ((cfs t).intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
      exact congrArg (_ + ·) (mass t)
    change 1 + a * (2*K 0) - r ≤ M t at hmt
    unfold y
    linarith
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < x t :=
    (hx.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (lt_mem_nhds (show 0 < x 0 by rw [x0]; norm_num))
  obtain ⟨d, hd0, hdx⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and near).exists
  change 0 < d at hd0
  have yd : 1 < y d := by
    have pos (s : ℝ) (hs : s ∈ Icc 0 d) : 0 < f d s := by
      have p := hdx.trans_le (xa.antitoneOn hs.1 hd0.le hs.2)
      exact mul_pos (hp _ (sub_nonneg.mpr hs.2)) (pow_pos p 3)
    have h := integral_pos hd0 (cfs d).continuousOn
      (fun s hs => (pos s ⟨hs.1.le, hs.2⟩).le)
      ⟨d, right_mem_Icc.mpr hd0.le, pos d (right_mem_Icc.mpr hd0.le)⟩
    exact lt_add_of_pos_right _ h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (yt.eventually (eventually_le_atBot 1))
  have dt : d < T := lt_of_not_ge fun h => yd.not_ge (hT d h)
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 T).Nonempty from ⟨d, hd0.le, dt.le⟩) hy.continuousOn
  have yb : 1 < y b := yd.trans_le (hmax ⟨hd0.le, dt.le⟩)
  have bp : 0 < b := hb.1.lt_of_ne (by intro e; rw [← e, y0] at yb; exact lt_irrefl _ yb)
  refine ⟨x, y, hx, hy, ?_, x0, y0, xa, ⟨a, ha, ?_⟩, ⟨b, bp, yb, ?_⟩, xt, yt⟩
  · intro t _
    refine ⟨?_, rfl⟩
    simp only [x, mul_neg, mul_one, intervalIntegral.integral_neg, mass]
    exact sub_eq_add_neg _ _
  · exact (cube (show x a < 0 by linarith)).trans_le (by norm_num)
  · intro s hs
    rcases le_total s T with H | H
    · exact hmax ⟨hs, H⟩
    · exact (hT s H).trans yb.le
