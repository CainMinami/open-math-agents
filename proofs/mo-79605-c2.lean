import OMAStatements.S_mo_79605_c2

open Filter Metric FormalMultilinearSeries
open scoped Topology NNReal ENNReal
open OMA.S_mo_79605_c2

namespace ZetaLaurent

private noncomputable def Z : ℂ → ℂ :=
  Function.update (fun z ↦ (z - 1) * riemannZeta z) 1 1

private lemma Z_eq {z : ℂ} (hz : z ≠ 1) : Z z = (z - 1) * riemannZeta z :=
  Function.update_of_ne hz _ _

private lemma Z_zero {z : ℂ} : Z z = 0 ↔ riemannZeta z = 0 := by
  by_cases hz : z = 1
  · simp [hz, Z, riemannZeta_one_ne_zero]
  rw [Z_eq hz, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hz)]

private lemma Z_an (z : ℂ) : AnalyticAt ℂ Z z := by
  have ha : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ Z w := by
    intro w hw
    refine ((analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))).mul
      (analyticOn_riemannZeta w hw)).congr ?_
    filter_upwards [eventually_ne_nhds hw] with u hu using (Z_eq hu).symm
  rcases eq_or_ne z 1 with rfl | h
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with w hw using (ha w hw).differentiableAt
    · simpa only [Z, continuousAt_update_same] using riemannZeta_residue_one
  exact ha z h

private lemma other_bound {ρ z : ℂ} (hz : riemannZeta z = 0) (hne : z ≠ ρ) :
    gap ρ ≤ edist z ρ :=
  iInf_le (fun w : {w : ℂ // riemannZeta w = 0 ∧ w ≠ ρ} ↦ edist (w : ℂ) ρ) ⟨z, hz, hne⟩

private lemma exact_radius {ρ : ℂ} {m : ℕ} {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p ρ)
    (he : ∀ᶠ z in 𝓝 ρ, f z * Z z = (z - ρ)^m * (z - 1))
    (ha : ∀ z, edist z ρ < gap ρ → AnalyticAt ℂ f z) :
    p.radius = gap ρ := by
  apply le_antisymm
  · refine le_iInf fun ⟨w, hw, hwρ⟩ ↦ ?_
    change p.radius ≤ edist w ρ
    by_contra! h
    obtain ⟨r, hwr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hw' : w ∈ ball ρ (r : ℝ) := edist_lt_coe.mp hwr
    have hr0 : 0 < (r : ℝ) := dist_nonneg.trans_lt (mem_ball.mp hw')
    have hsum : AnalyticOnNhd ℂ (fun z ↦ p.sum (z - ρ) * Z z) (ball ρ r) := by
      intro z hz
      have hz' : z - ρ ∈ eball 0 p.radius := by
        rw [mem_eball, edist_dist, dist_zero_right, ← dist_eq_norm, ← edist_dist]
        exact lt_trans (edist_lt_coe.mpr (mem_ball.mp hz)) hr
      have hsub : AnalyticAt ℂ (fun u ↦ u - ρ) z := analyticAt_id.sub analyticAt_const
      exact ((FormalMultilinearSeries.analyticOnNhd _ hz').comp (f := fun u ↦ u - ρ) hsub).mul (Z_an z)
    have hpoly : AnalyticOnNhd ℂ (fun z ↦ (z - ρ)^m * (z - 1)) (ball ρ r) := by
      intro z _
      exact ((analyticAt_id.sub analyticAt_const).pow _).mul
        (analyticAt_id.sub analyticAt_const)
    have hl : (fun z ↦ p.sum (z - ρ) * Z z) =ᶠ[𝓝 ρ] fun z ↦ (z - ρ)^m * (z - 1) := by
      filter_upwards [hp.eventually_hasSum_sub, he] with z hz hez
      rw [show p.sum (z - ρ) = f z from hz.tsum_eq, hez]
    have hw1 : w ≠ 1 := fun e ↦ riemannZeta_one_ne_zero (e ▸ hw)
    have hh := hsum.eqOn_of_preconnected_of_eventuallyEq hpoly
      (convex_ball ρ (r : ℝ)).isPreconnected (mem_ball_self hr0) hl hw'
    simp only [Z_zero.mpr hw, mul_zero] at hh
    exact (mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hwρ)) (sub_ne_zero.mpr hw1)) hh.symm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    by_cases h : r = 0
    · simp [h]
    have hd : DifferentiableOn ℂ f (closedBall ρ (r : ℝ)) := by
      intro z hz
      have ez : edist z ρ ≤ r := edist_le_coe.mpr (mem_closedBall.mp hz)
      exact (ha z (ez.trans_lt hr)).differentiableAt.differentiableWithinAt
    have hb := hd.hasFPowerSeriesOnBall (R := r) (pos_of_ne_zero h)
    rw [hp.eq_formalMultilinearSeries hb.hasFPowerSeriesAt]
    exact hb.r_le

private lemma growth_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    growth p.coeff = p.radius⁻¹ := by
  have h (n : ℕ) : ‖p n‖₊ = ‖p.coeff n‖₊ := NNReal.eq norm_apply_eq_norm_coef
  simp only [growth, radius_inv_eq_limsup, h]

private lemma growth_tail (p : FormalMultilinearSeries ℂ ℂ ℂ) (m : ℕ) :
    growth (fun n ↦ p.coeff (n + m)) = p.radius⁻¹ := by
  induction m generalizing p with
  | zero => exact growth_coeff p
  | succ m ih =>
    have h : p.fslope.radius = p.radius := by
      refine Eq.trans ?_ p.radius_shift
      simp only [radius, shift, ContinuousMultilinearMap.curryRight_norm,
        norm_apply_eq_norm_coef, coeff_fslope]
    simpa only [coeff_fslope, Nat.add_assoc, h] using ih p.fslope

private lemma local_result (ρ : ℂ) (hρ : ZeroInStrip ρ) :
    ∃ a, Laurent ρ a ∧ 0 < gap ρ ∧ gap ρ < ⊤ ∧ growth a = (gap ρ)⁻¹ := by
  have h1 : ρ ≠ 1 := fun e ↦ riemannZeta_one_ne_zero (e ▸ hρ.2.2)
  have ha := analyticOn_riemannZeta ρ h1
  have hn : ¬ ∀ᶠ z in 𝓝 ρ, riemannZeta z = 0 := by
    intro h
    have hid := analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (z₀ := ρ) h1 h
    have h0 : riemannZeta 0 = 0 := hid (by simp)
    norm_num [riemannZeta_zero] at h0
  obtain ⟨m, g, hg, hg0, he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hord : analyticOrderAt riemannZeta ρ = m :=
    ha.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hg0, he⟩
  have hm : 0 < m := by
    by_contra! h
    have h' := he.self_of_nhds
    simp [Nat.eq_zero_of_le_zero h, hρ.2.2, Ne.symm hg0] at h'
  simp only [smul_eq_mul] at he
  let f := Function.update (fun z ↦ (z - ρ)^m * (z - 1) / Z z) ρ (g ρ)⁻¹
  have hf : g⁻¹ =ᶠ[𝓝 ρ] f := by
    filter_upwards [he, eventually_ne_nhds h1, hg.continuousAt.eventually_ne hg0]
      with z hz hz1 hgz
    rcases eq_or_ne z ρ with rfl | hne
    · simp [f]
    simp only [f, Function.update_of_ne hne, Z_eq hz1, hz, Pi.inv_apply]
    have hzr := sub_ne_zero.mpr hne
    have hzo := sub_ne_zero.mpr hz1
    field_simp
  have hfρ := (hg.inv hg0).congr hf
  obtain ⟨p, hp⟩ := hfρ
  have heq : ∀ᶠ z in 𝓝 ρ, f z * Z z = (z - ρ)^m * (z - 1) := by
    filter_upwards [he, hf, eventually_ne_nhds h1, hg.continuousAt.eventually_ne hg0]
      with z hz hfz hz1 hgz
    rw [← hfz, Pi.inv_apply, Z_eq hz1, hz]
    field_simp
  have han : ∀ z, edist z ρ < gap ρ → AnalyticAt ℂ f z := by
    intro z hz
    rcases eq_or_ne z ρ with rfl | hne
    · exact ⟨p, hp⟩
    have hnz : Z z ≠ 0 := fun h ↦ (other_bound (Z_zero.mp h) hne).not_gt hz
    have hnum : AnalyticAt ℂ (fun w ↦ (w - ρ)^m * (w - 1)) z :=
      ((analyticAt_id.sub analyticAt_const).pow _).mul (analyticAt_id.sub analyticAt_const)
    refine (hnum.div (Z_an z) hnz).congr ?_
    filter_upwards [eventually_ne_nhds hne] with w hw using (Function.update_of_ne hw _ _).symm
  have hr := exact_radius hp heq han
  have ht : gap ρ < ⊤ := by
    have ht0 : riemannZeta (-2) = 0 := by
      simpa using riemannZeta_neg_two_mul_nat_add_one 0
    have hne : (-2 : ℂ) ≠ ρ := by
      intro h
      have := hρ.1
      rw [← h] at this
      norm_num at this
    exact (other_bound ht0 hne).trans_lt (edist_lt_top _ _)
  refine ⟨fun n ↦ p.coeff (n + m), ⟨m, p.coeff, hm, hord, ?_, fun _ ↦ rfl, ?_⟩,
    hr ▸ hp.radius_pos, ht, (growth_tail p m).trans (congrArg Inv.inv hr)⟩
  · rw [coeff, hp.coeff_zero, ← hf.self_of_nhds, Pi.inv_apply]
    exact inv_ne_zero hg0
  · apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hp.eventually_hasSum_sub, hf, he] with z hs hfz hz
    simp only [apply_eq_pow_smul_coeff, smul_eq_mul] at hs
    rw [hz, mul_inv, mul_comm _ (g z)⁻¹]
    simpa only [← hfz, Pi.inv_apply, div_eq_mul_inv, mul_comm (p.coeff _)] using
      hs.div_const ((z - ρ)^m)

private lemma rate (a : ℕ → ℂ) : growth a = (ofScalars ℂ a).radius⁻¹ := by
  have h : (ofScalars ℂ a).coeff = a := funext fun _ ↦ coeff_ofScalars
  simpa only [h] using growth_coeff (ofScalars ℂ a)

private lemma rate_sub {s a : ℕ → ℂ} (h : growth s < growth a) :
    growth (s - a) = growth a := by
  rw [rate, rate, ENNReal.inv_lt_inv] at h
  rw [rate, rate, ofScalars_sub]
  have hmin (p q : FormalMultilinearSeries ℂ ℂ ℂ) :
      min p.radius q.radius ≤ (p - q).radius := by
    simpa only [sub_eq_add_neg, radius_neg] using min_radius_le_radius_add p (-q)
  congr 1
  apply le_antisymm
  · have hh := hmin (ofScalars ℂ s) (ofScalars ℂ s - ofScalars ℂ a)
    rw [sub_sub_cancel, min_le_iff] at hh
    exact hh.resolve_left h.not_ge
  · simpa only [min_eq_right h.le] using hmin (ofScalars ℂ s) (ofScalars ℂ a)

private lemma reflected (ρ : StripZero) : ZeroInStrip (1 - (ρ : ℂ)) := by
  obtain ⟨hpos, hlt, hz⟩ := ρ.property
  have hn (n : ℕ) : (ρ : ℂ) ≠ -↑n := by
    intro e
    rw [e, Complex.neg_re, Complex.natCast_re] at hpos
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hpos
  have h1 : (ρ : ℂ) ≠ 1 := fun e ↦ riemannZeta_one_ne_zero (e ▸ hz)
  unfold ZeroInStrip
  rw [Complex.sub_re, Complex.one_re, riemannZeta_one_sub hn h1, hz, mul_zero]
  exact ⟨sub_pos.mpr hlt, sub_lt_self _ hpos, rfl⟩

private lemma abs_bound {ι : Type} (b : ι → ℕ → ℂ)
    (hb : ∀ n, Summable (fun i ↦ b i n)) (i : ι) :
    growth (b i) ≤ growth (fun n ↦ ↑(∑' j, ‖b j n‖)) := by
  refine limsup_le_limsup ?_
  refine Eventually.of_forall fun n ↦ ENNReal.coe_le_coe.mpr
    (NNReal.rpow_le_rpow (NNReal.coe_le_coe.mp ?_) (by positivity))
  simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
  exact ((hb n).norm.le_tsum i (fun _ _ ↦ norm_nonneg _)).trans (le_abs_self _)

private lemma remainder {ι : Type} (b : ι → ℕ → ℂ) (s : ℕ → ℂ)
    (hs : ∀ n, HasSum (fun i ↦ b i n) (s n)) (i : ι) :
    (fun n ↦ ∑' j : {j : ι // j ≠ i}, b j.val n) = s - b i := by
  classical
  funext n
  have h := (hs n).summable.sum_add_tsum_compl (s := {i})
  rw [Finset.sum_singleton, (hs n).tsum_eq, Finset.coe_singleton] at h
  exact eq_sub_of_add_eq' h

private lemma regular_series {ρ : ℂ} {m : ℕ} {c : ℕ → ℂ}
    (hc : ∀ᶠ z in 𝓝[≠] ρ, HasSum (fun j ↦ c j * (z - ρ)^j / (z - ρ)^m) (riemannZeta z)⁻¹) :
    HasFPowerSeriesAt (Function.update (fun z ↦ (riemannZeta z)⁻¹ * (z - ρ)^m) ρ (c 0))
      (ofScalars ℂ c) ρ := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [eventually_nhdsWithin_iff.mp hc] with z hz
  by_cases h : z = ρ
  · subst z
    simpa only [sub_self, coeff_ofScalars, Function.update_self] using
      (HasSum.hasSum_at_zero (𝕜 := ℂ) c)
  rw [Function.update_of_ne h]
  simpa only [coeff_ofScalars, smul_eq_mul, div_mul_cancel₀ _ (pow_ne_zero m (sub_ne_zero.mpr h)),
    mul_comm (c _)] using (hz h).mul_right ((z - ρ)^m)

private lemma unique_laurent {ρ : ℂ} {a b : ℕ → ℂ}
    (ha : Laurent ρ a) (hb : Laurent ρ b) : a = b := by
  obtain ⟨m, c, _, hm, _, hca, hc⟩ := ha
  obtain ⟨k, d, _, hk, _, hdb, hd⟩ := hb
  have hmk : m = k := by exact_mod_cast hm.symm.trans hk
  subst k
  have p := regular_series hc
  have q := regular_series hd
  have hcd : ofScalars ℂ c = ofScalars ℂ d := by
    apply p.eq_formalMultilinearSeries_of_eventually q
    apply (p.analyticAt.frequently_eq_iff_eventually_eq q.analyticAt).mp
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Function.update_of_ne hz, Function.update_of_ne hz]
  funext n
  rw [hca, hdb, ← coeff_ofScalars (p := c), hcd, coeff_ofScalars]

open ComplexConjugate
private lemma strip_conj {ρ : ℂ} (h : ZeroInStrip ρ) : ZeroInStrip (conj ρ) :=
  ⟨h.1, h.2.1, by simp [h.2.2]⟩

private lemma conj_laurent {ρ : ℂ} {a : ℕ → ℂ} (ha : Laurent ρ a)
    (ho : analyticOrderAt riemannZeta (conj ρ) = analyticOrderAt riemannZeta ρ) :
    Laurent (conj ρ) (fun n ↦ conj (a n)) := by
  obtain ⟨m, c, hm, he, h0, heq, hc⟩ := ha
  refine ⟨m, fun n ↦ conj (c n), hm, ho.trans he, by simpa using h0,
    fun n ↦ congrArg _ (heq n), ?_⟩
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (conj ρ)) (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.tendsto (conj ρ)).mono_left
        (nhdsWithin_le_nhds (s := {conj ρ}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with z hz
    change conj z ≠ ρ
    intro h
    exact hz (by rw [← h]; simp)
  filter_upwards [ht.eventually hc] with z hz
  simpa using (Complex.hasSum_conj'.mpr hz)

private noncomputable def reflectConj (ρ : StripZero) :
    StripZero := ⟨conj (ρ : ℂ), strip_conj ρ.property⟩

private lemma real_sum (l : ℂ → ℕ → ℂ) (hl : ∀ ρ, ZeroInStrip ρ → Laurent ρ (l ρ))
    (hd : ∀ ρ : StripZero, deriv riemannZeta (ρ : ℂ) ≠ 0)
    (s : ℕ → ℂ) (hs : ∀ n, HasSum (fun ρ ↦ term l ρ n) (s n)) (n : ℕ) : (s n).im = 0 := by
  have ho {z : ℂ} (h : ZeroInStrip z) : analyticOrderAt riemannZeta z = 1 := by
    have hz1 : z ≠ 1 := fun e ↦ riemannZeta_one_ne_zero (e ▸ h.2.2)
    exact (analyticOn_riemannZeta z hz1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      h.2.2 (hd ⟨z, h⟩)
  have hder (z : ℂ) : deriv riemannZeta (conj z) = conj (deriv riemannZeta z) := by
    have hf : conj ∘ riemannZeta ∘ conj = riemannZeta := by ext1 w; simp
    have h := congrFun (deriv_conj_conj (f := riemannZeta)) (conj z)
    rw [hf] at h
    simpa using h
  have hterm (ρ : StripZero) : term l (reflectConj ρ) n = conj (term l ρ n) := by
    have h := reflected ρ
    have he := unique_laurent (hl _ (strip_conj h))
      (conj_laurent (hl _ h) ((ho (strip_conj h)).trans (ho h).symm))
    rw [map_sub, map_one] at he
    simp only [term, reflectConj, he, hder, map_div₀, map_mul]
  have hi : Function.Involutive reflectConj := by
    intro ρ
    apply Subtype.ext
    simp [reflectConj]
  have h := (hi.toPerm.tsum_eq (fun ρ ↦ term l ρ n))
  change (∑' ρ, term l (reflectConj ρ) n) = _ at h
  simp_rw [hterm, ← Complex.conj_tsum, (hs n).tsum_eq] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith

private lemma large_rate (h : SmallGaps) {B : ℝ≥0∞} (hB : B < ⊤) :
    ∃ ρ : StripZero, B < (gap (ρ : ℂ))⁻¹ := by
  obtain ⟨ρ, τ, hne, hd⟩ := h B⁻¹ (ENNReal.inv_pos.mpr hB.ne)
  have hlt : gap (ρ : ℂ) < B⁻¹ :=
    (other_bound τ.property.2.2 (fun e ↦ hne (Subtype.ext e))).trans_lt hd
  exact ⟨ρ, by simpa only [inv_inv] using ENNReal.inv_lt_inv.mpr hlt⟩

private lemma many_large (l : ℂ → ℕ → ℂ)
    (hl : ∀ ρ, ZeroInStrip ρ → growth (l ρ) = (gap ρ)⁻¹)
    (hp : ∀ ρ, ZeroInStrip ρ → 0 < gap ρ)
    (h : SmallGaps) (B : ℝ≥0∞) (hB : B < ⊤) :
    {ρ : StripZero | B < growth (l (ρ : ℂ))}.Infinite := by
  intro hf
  obtain ⟨ρ, hρ⟩ := large_rate h hB
  rw [← hl _ ρ.property] at hρ
  obtain ⟨τ, hτ, hmax⟩ := Set.exists_max_image _ (fun z : StripZero ↦ growth (l (z : ℂ)))
    hf ⟨ρ, hρ⟩
  have ht : growth (l (τ : ℂ)) < ⊤ := by
    rw [hl _ τ.property, ENNReal.inv_lt_top]
    exact hp _ τ.property
  obtain ⟨w, hw⟩ := large_rate h ht
  rw [← hl _ w.property] at hw
  exact hw.not_ge (hmax w (lt_trans hτ hw))

end ZetaLaurent

open ZetaLaurent

theorem OMA.solution : type_of% @OMA.S_mo_79605_c2.main := by
  classical
  choose! l hl using local_result
  refine ⟨l, fun ρ hρ ↦ ⟨(hl ρ hρ).1, fun a ha ↦ unique_laurent ha (hl ρ hρ).1,
    (hl ρ hρ).2⟩, many_large l (fun ρ hρ ↦ (hl ρ hρ).2.2.2)
      (fun ρ hρ ↦ (hl ρ hρ).2.1), ?_⟩
  intro hsimple s hs
  refine ⟨real_sum l (fun ρ hρ ↦ (hl ρ hρ).1) hsimple s hs, ?_⟩
  have hterm (ρ : StripZero) : growth (term l ρ) = (gap (1 - (ρ : ℂ)))⁻¹ := by
    have hz : (ρ : ℂ) ≠ 0 := by
      intro e
      have h := ρ.property.1
      rw [e, Complex.zero_re] at h
      exact lt_irrefl _ h
    let d := (ρ : ℂ) * deriv riemannZeta (ρ : ℂ)
    have hd : d ≠ 0 := mul_ne_zero hz (hsimple ρ)
    have he : term l ρ = d⁻¹ • l (1 - (ρ : ℂ)) := by
      funext n
      simp [term, div_eq_mul_inv, d, mul_comm]
    rw [he, rate, ofScalars_smul, radius_smul_eq _ (inv_ne_zero hd), ← rate]
    exact (hl _ (reflected ρ)).2.2.2
  have hbound (ρ : StripZero) : (gap (1 - (ρ : ℂ)))⁻¹ ≤
      growth (fun n ↦ ↑(∑' τ, ‖term l τ n‖)) :=
    (hterm ρ).symm.le.trans (abs_bound (term l) (fun n ↦ (hs n).summable) ρ)
  constructor
  · intro hg
    by_contra h
    obtain ⟨ρ, hρ⟩ := large_rate hg (lt_top_iff_ne_top.mpr h)
    have hb := hbound ⟨1 - (ρ : ℂ), reflected ρ⟩
    simp only [sub_sub_cancel] at hb
    exact hρ.not_ge hb
  intro ρ
  refine ⟨hterm ρ, hbound ρ, ?_⟩
  intro h
  rw [remainder (term l) s hs ρ, ← hterm ρ]
  exact rate_sub (h.trans_eq (hterm ρ).symm)
