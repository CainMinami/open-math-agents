import OMAStatements.S_mo_307189_c2

open Filter Topology ValueDistribution MeromorphicOn Function Asymptotics OMA.S_mo_307189_c2

private lemma comparison {f : ℂ → ℂ} (hf : Meromorphic f) (a : WithTop ℂ) :
    ∃ C : ℝ, ∀ r, |characteristic f a r - characteristic f ⊤ r| ≤ C := by
  induction a using WithTop.recTopCoe with
  | top => exact ⟨0, by simp⟩
  | coe b =>
    let g := f - fun _ => b
    have hg : Meromorphic g := hf.sub (fun _ => analyticAt_const.meromorphicAt)
    have he : characteristic f ↑b = characteristic g⁻¹ ⊤ := by
      unfold characteristic
      rw [proximity_coe_eq_proximity_sub_const_zero, proximity_zero_of_complexValued,
        proximity_top, logCounting_coe, logCounting_top, divisor_inv, negPart_neg]
      rfl
    rw [he]
    refine ⟨max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| + (Real.posLog ‖b‖ + Real.log 2), fun r => ?_⟩
    exact (abs_sub_le _ (characteristic g ⊤ r) _).trans
      (add_le_add (by rw [abs_sub_comm]; exact characteristic_sub_characteristic_inv_le hg)
        (by rw [abs_sub_comm]; exact abs_characteristic_sub_characteristic_shift_le (a₀ := b) hf))

private lemma countGrowth (f : ℂ → ℂ) (a : WithTop ℂ) (ha : fiberDivisor f a ≠ 0) :
    Tendsto (logCounting f a) atTop atTop := by
  have hd : 0 ≤ fiberDivisor f a := by
    induction a using WithTop.recTopCoe with
    | top => exact negPart_nonneg _
    | coe b => exact posPart_nonneg _
  have he : logCounting f a = (fiberDivisor f a).logCounting := by
    induction a using WithTop.recTopCoe with
    | top => exact logCounting_top
    | coe b => exact logCounting_coe
  apply tendsto_atTop.2
  intro B
  by_cases h : ∃ r : ℝ, 1 ≤ r ∧ B ≤ logCounting f a r
  · obtain ⟨r, hr, hb⟩ := h
    filter_upwards [eventually_ge_atTop r] with s hs
    exact hb.trans (logCounting_monotoneOn (show 0 < r by linarith)
      (show 0 < s by linarith) hs)
  exfalso
  apply ha
  rw [locallyFinsuppWithin.zero_iff_logCounting_bounded hd, ← he]
  apply isBigO_iff.2
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (logCounting_nonneg hr : 0 ≤ logCounting f a r),
    Pi.one_apply, abs_one, mul_one] using
    (le_of_not_ge (fun hb => h ⟨r, hr, hb⟩) : logCounting f a r ≤ B)

private lemma growth {f : ℂ → ℂ} (hf : Meromorphic f)
    (hn : ∃ z, AnalyticAt ℂ f z ∧ ¬ EventuallyConst f (𝓝[≠] z)) :
    Tendsto (characteristic f ⊤) atTop atTop := by
  obtain ⟨z, hz, hn⟩ := hn
  let g := fun w => f w - f z
  have hg : Meromorphic g := hf.sub (fun _ => analyticAt_const.meromorphicAt)
  have hp : 0 < meromorphicOrderAt g z := by
    apply (tendsto_zero_iff_meromorphicOrderAt_pos (hg z)).mp
    simpa [g] using (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto f (𝓝[≠] z) (𝓝 (f z))).sub (tendsto_const_nhds (x := f z))
  have ht : meromorphicOrderAt g z ≠ ⊤ := fun h =>
    hn (eventuallyConst_nhdsNE_iff_meromorphicOrderAt_sub_eq_top.mpr ⟨f z, h⟩)
  have hd : fiberDivisor f ↑(f z) ≠ 0 := by
    change (divisor g Set.univ)⁺ ≠ 0
    intro h
    have hle := le_posPart (divisor g Set.univ)
    rw [h] at hle
    have hz' : divisor g Set.univ z ≤ 0 := hle z
    rw [divisor_apply hg.meromorphicOn (Set.mem_univ z)] at hz'
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← hk, WithTop.untop₀_coe] at hz'
    rw [← hk] at hp
    exact hp.not_ge (by exact_mod_cast hz')
  obtain ⟨C, hc⟩ := comparison hf ↑(f z)
  apply tendsto_atTop.2
  intro B
  filter_upwards [(countGrowth _ _ hd).eventually (eventually_ge_atTop (B+C))] with r hr
  have h := (abs_le.mp (hc r)).2
  simp only [characteristic, Pi.add_apply] at h ⊢
  change B + C ≤ logCounting f ↑(f z) r at hr
  linarith [show 0 ≤ proximity f ↑(f z) r from proximity_nonneg r]


private lemma complements {u v : ℝ → ℝ}
    (hu : ∀ᶠ r in atTop, 0 ≤ u r) (hv : ∀ᶠ r in atTop, 0 ≤ v r)
    (hs : Tendsto (u + v) atTop (𝓝 1)) :
    0 ≤ liminf u atTop ∧ limsup u atTop ≤ 1 ∧
      limsup u atTop = 1 - liminf v atTop := by
  have h2 := hs.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have ul : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, eventually_map.2 hu⟩
  have vl : IsBoundedUnder (· ≥ ·) atTop v := ⟨0, eventually_map.2 hv⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨2, eventually_map.2 ?_⟩
    filter_upwards [h2, hv] with r hr h
    change u r + v r < 2 at hr
    linarith
  have vb : IsBoundedUnder (· ≤ ·) atTop v := by
    refine ⟨2, eventually_map.2 ?_⟩
    filter_upwards [h2, hu] with r hr h
    change u r + v r < 2 at hr
    linarith
  have h1 := le_limsup_add ub ul.isCoboundedUnder_le vb vl
  have h3 := liminf_add_le ul ub vl vb.isCoboundedUnder_ge
  rw [hs.limsup_eq] at h1
  rw [hs.liminf_eq] at h3
  have h4 := le_liminf_of_le vb.isCoboundedUnder_ge hv
  exact ⟨le_liminf_of_le ub.isCoboundedUnder_ge hu, by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_307189_c2.main := by
  intro f hf hn a n m
  have ht := growth hf hn
  let T := characteristic f ⊤
  have hp : ∀ᶠ r in atTop, 0 < T r := ht.eventually (eventually_gt_atTop 0)
  have hpos : (∀ᶠ r in atTop, 0 < n r) ↔ fiberDivisor f a ≠ 0 := by
    constructor
    · intro h hzero
      have he : logCounting f a = (fiberDivisor f a).logCounting := by
        induction a using WithTop.recTopCoe with
        | top => exact logCounting_top
        | coe b => exact logCounting_coe
      obtain ⟨r, hr⟩ := h.exists
      simp [n, he, hzero] at hr
    · intro ha
      filter_upwards [hp, (countGrowth f a ha).eventually (eventually_gt_atTop 0)]
        with r hr h using div_pos h hr
  have hN : ∀ᶠ r in atTop, 0 ≤ n r := by
    filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with r hr h using
      div_nonneg (logCounting_nonneg h) hr.le
  have hM : ∀ᶠ r in atTop, 0 ≤ m r := by
    filter_upwards [hp] with r hr using div_nonneg (proximity_nonneg r) hr.le
  obtain ⟨C, hc⟩ := comparison hf a
  have hs : Tendsto (n + m) atTop (𝓝 1) := by
    have lo : Tendsto (fun r => 1 + (-C) / T r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := -C)).div_atTop ht)
    have hi : Tendsto (fun r => 1 + C / T r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := C)).div_atTop ht)
    have both : ∀ᶠ r in atTop, 1 + (-C) / T r ≤ (n + m) r ∧
        (n + m) r ≤ 1 + C / T r := by
      filter_upwards [hp] with r hr
      have H : -C ≤ proximity f a r + logCounting f a r - T r ∧
          proximity f a r + logCounting f a r - T r ≤ C := abs_le.mp (hc r)
      change 1 + -C / T r ≤ logCounting f a r / T r + proximity f a r / T r ∧
        logCounting f a r / T r + proximity f a r / T r ≤ 1 + C / T r
      constructor <;> field_simp <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  obtain ⟨hl, hu, he⟩ := complements hN hM hs
  have he' := (complements hM hN (by rwa [add_comm])).2.2
  have hv : ∀ L : ℝ, Tendsto n atTop (𝓝 L) ↔ Tendsto m atTop (𝓝 (1 - L)) := by
    intro L
    constructor
    · intro h
      simpa [add_comm] using hs.sub h
    · intro h
      simpa using hs.sub h
  refine ⟨hpos, hl, hu, he, by linarith, hv, ?_⟩
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨1 - L, by linarith, (hv L).mp h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨1 - d, by linarith, (hv _).mpr (by simpa using h)⟩
