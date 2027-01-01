import OMAStatements.S_mo_273497_c2

open Filter Topology Set Metric Complex

private lemma factorSlope (f : ℂ → ℂ) (a z : ℂ) :
    (z-a) * dslope f a z = f z - f a := sub_smul_dslope f a z

private lemma primitiveLocal {B : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ B p) :
    ∃ U : ℂ → ℂ, ∀ᶠ z in 𝓝 p, HasDerivAt U (B z) z := by
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ B (ball p r) :=
    fun z hz => (he hz).differentiableAt.differentiableWithinAt
  obtain ⟨U, hU⟩ := hd.isExactOn_ball
  exact ⟨U, (eventually_mem_set.mpr (ball_mem_nhds p hr)).mono hU⟩

-- After removing the logarithmic term, the pulled-back differential is exact.
private lemma pullback {f F : ℂ → ℂ} {a p : ℂ}
    (hf : AnalyticAt ℂ f p) (ha : f p = a) (hn : deriv f p ≠ 0)
    {P : FormalMultilinearSeries ℂ ℂ ℂ} (hF : HasFPowerSeriesAt F P a) (k : ℕ) :
    ∃ U : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] p, HasDerivAt U
      (F (f z) * deriv f z / (f z-a)^(k+1) - P.coeff k * (z-p)⁻¹) z := by
  let d := dslope f p
  have hd : AnalyticAt ℂ d p := by
    obtain ⟨Q,hQ⟩ := hf
    exact ⟨_, hQ.has_fpower_series_dslope_fslope⟩
  have hd0 : d p ≠ 0 := by simpa [d] using hn
  have fac (z : ℂ) : (z-p)*d z = f z-a := ha ▸ factorSlope f p z
  have hne : ∀ᶠ z in 𝓝[≠] p, f z - a ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, (hd.continuousAt.eventually_ne hd0).filter_mono
      nhdsWithin_le_nhds] with z hz hz'
    rw [← fac]
    exact mul_ne_zero (sub_ne_zero.mpr hz) hz'
  induction k generalizing F P with
  | zero =>
    let B := fun z => dslope F a (f z) * deriv f z + F a * (deriv d z / d z)
    have hS : AnalyticAt ℂ (dslope F a) (f p) := by
      rw [ha]
      exact ⟨_, hF.has_fpower_series_dslope_fslope⟩
    have hB : AnalyticAt ℂ B p :=
      ((hS.comp hf).mul hf.deriv).add (analyticAt_const.mul (hd.deriv.div hd hd0))
    obtain ⟨U,hU⟩ := primitiveLocal hB
    refine ⟨U, ?_⟩
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hU, hd.eventually_analyticAt, hf.eventually_analyticAt,
      hd.continuousAt.eventually_ne hd0] with z hu dz fz dn hz
    have zp : z-p ≠ 0 := sub_ne_zero.mpr hz
    have df : deriv f z = d z + (z-p)*deriv d z := by
      have h := (((hasDerivAt_id' z).sub_const p).mul dz.differentiableAt.hasDerivAt)
      have he : HasDerivAt (fun x => f x-a) (1*d z+(z-p)*deriv d z) z :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun x => (fac x).symm)
      simpa using ((fz.differentiableAt.hasDerivAt.sub_const a).unique he)
    have c0 : P.coeff 0 = F a := hF.coeff_zero 1
    have ex : F (f z) = (f z-a)*dslope F a (f z) + F a := by
      rw [factorSlope, sub_add_cancel]
    convert! hu using 1
    dsimp [B]
    rw [c0, ex, ← fac, df]
    field_simp
    ring
  | succ k ih =>
    obtain ⟨U,hU⟩ := ih hF.has_fpower_series_dslope_fslope
    let V := fun z => (-F a / ((k:ℂ)+1)) / (f z-a)^(k+1)
    refine ⟨U + V, ?_⟩
    filter_upwards [hU, hne, hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z hu nz fz
    have hv : HasDerivAt V (F a * deriv f z / (f z-a)^(k+2)) z := by
      have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      convert! (hasDerivAt_const z (-F a / ((k:ℂ)+1))).div
        ((fz.differentiableAt.hasDerivAt.sub_const a).pow (k+1)) (pow_ne_zero _ nz) using 1
      simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp
      ring
    convert! hu.add hv using 1
    rw [FormalMultilinearSeries.coeff_fslope]
    have ex : F (f z) = (f z-a)*dslope F a (f z) + F a := by
      rw [factorSlope, sub_add_cancel]
    rw [ex]
    simp only [pow_succ]
    field_simp
    ring

private lemma residueIntegral {g U : ℂ → ℂ} {p c : ℂ}
    (h : ∀ᶠ z in 𝓝[≠] p, ContinuousAt g z ∧ HasDerivAt U (g z - c*(z-p)⁻¹) z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∮ z in C(p, r), g z) = c * (2*Real.pi*I) := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds]
    with r hr he
  change 0 < r at hr
  have ne (z : ℂ) (hz : z ∈ sphere p r) : z ≠ p :=
    dist_pos.mp ((mem_sphere.mp hz).symm ▸ hr : 0 < dist z p)
  have hs (z : ℂ) (hz : z ∈ sphere p r) :=
    hb (y := z) (by rwa [mem_sphere.mp hz]) (ne z hz)
  have hg : ContinuousOn g (sphere p r) := fun z hz => (hs z hz).1.continuousWithinAt
  have hi : ContinuousOn (fun z => c*(z-p)⁻¹) (sphere p r) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz => sub_ne_zero.mpr (ne z hz))
  have hz : (∮ z in C(p, r), g z - c*(z-p)⁻¹) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := U) hr.le
      fun z hzm => (hs z hzm).2.hasDerivWithinAt
  rw [circleIntegral.integral_sub (hg.circleIntegrable hr.le) (hi.circleIntegrable hr.le),
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_center_inv p hr.ne'] at hz
  exact sub_eq_zero.mp hz

theorem OMA.solution : type_of% @OMA.S_mo_273497_c2.main := by
  intro γ G Φ ψ s a w k hG hΦ hψ _ hmap hleft hright hs hsq ha _ hw
  have hp := hmap ha
  have hop : IsOpen G := hG.2.2.2.2.1
  have he : ψ ∘ Φ =ᶠ[𝓝 (ψ a)] id := by
    filter_upwards [hop.mem_nhds hp] with z hz
    exact hleft hz
  have hpa : Φ (ψ a) = a := hright ha
  have hψ' : AnalyticAt ℂ ψ (Φ (ψ a)) := hpa.symm ▸ hψ a ha
  have hchain := (hψ'.differentiableAt.hasDerivAt.comp (ψ a)
    (hΦ _ hp).differentiableAt.hasDerivAt).congr_of_eventuallyEq he.symm
  have hn : deriv Φ (ψ a) ≠ 0 := by
    have hh := hchain.unique (hasDerivAt_id (ψ a))
    intro h
    simp [h] at hh
  have sn : s (ψ a) ≠ 0 := by
    intro h
    apply hn
    rw [← hsq _ hp, h]
    norm_num
  let F := fun u => 1 / (s (ψ u)^3 * (ψ u-w))
  have hF : AnalyticAt ℂ F a :=
    analyticAt_const.div ((((hs _ hp).comp (hψ a ha)).pow 3).mul
      ((hψ a ha).sub analyticAt_const)) (mul_ne_zero (pow_ne_zero _ sn) (sub_ne_zero.mpr hw.symm))
  obtain ⟨P,hP⟩ := hF
  refine ⟨P,hP,?_⟩
  obtain ⟨U,hU⟩ := pullback (hΦ _ hp) hpa hn hP k
  apply residueIntegral (U := U)
  filter_upwards [hU, self_mem_nhdsWithin, (eventually_mem_set.mpr (hop.mem_nhds hp)).filter_mono
    nhdsWithin_le_nhds, ((hs _ hp).continuousAt.eventually_ne sn).filter_mono nhdsWithin_le_nhds,
    (continuousAt_id.eventually_ne (show id (ψ a) ≠ w from hw.symm)).filter_mono nhdsWithin_le_nhds]
    with z hu hz zg sz zw
  have nz : Φ z - a ≠ 0 := sub_ne_zero.mpr fun h => hz ((hleft zg).symm.trans (congrArg ψ h))
  have nw : z-w ≠ 0 := sub_ne_zero.mpr zw
  constructor
  · exact continuousAt_const.div ((((hΦ z zg).continuousAt.sub continuousAt_const).pow _).mul
      (hs z zg).continuousAt |>.mul (continuousAt_id.sub continuousAt_const))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nz) sz) nw)
  · convert! hu using 1
    dsimp [F]
    rw [hleft zg, ← hsq z zg]
    field_simp
