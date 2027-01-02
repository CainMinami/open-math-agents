import OMAStatements.S_mo_127161_c2

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace OMA.S_mo_127161_c2
noncomputable section

local instance finiteVar (ν : M) : IsFiniteMeasure ν.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

variable {S : Evolution} {μ σ φ : ℝ → ℝ}

private lemma testL (hd : ItoDiffusion S μ σ) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    Continuous (L μ σ φ) ∧ HasCompactSupport (L μ σ φ) := by
  have h1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  exact ⟨(hd.1.mul h1.continuous).add
    (((hd.2.1.pow 2).div_const 2).mul (h1.continuous_deriv le_rfl)),
    (hc.deriv.mul_left (f := μ)).add
      (hc.deriv.deriv.mul_left (f := fun x => σ x ^ 2 / 2))⟩

private def K (S : Evolution) (ψ : ℝ → ℝ) (t x : ℝ) :=
  ∫ y, ψ y ∂S.p t x

private lemma probBound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂P‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
    (ae_of_all P h)

/-- Take expectations of the compensated process, then exchange the time
and probability integrals. G is the expected drift extended to real times. -/
private lemma dynkin (hd : ItoDiffusion S μ σ) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) {C : ℝ} (hC : ∀ y, ‖L μ σ φ y‖ ≤ C) (x : ℝ) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ r, ‖G r‖ ≤ C) ∧ ∀ t : ℝ, 0 ≤ t →
      G t = K S (L μ σ φ) t x ∧
      K S φ t x = K S φ 0 x + ∫ r in (0 : ℝ)..t, G r := by
  obtain ⟨Ω, m, P, hP, F, X, hm, _, hpath, law, _, mart⟩ := hd.2.2 x
  have hX (t : ℝ) : Measurable (X t) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hL := (testL hd hφ hc).1
  let b : ℝ → Ω → ℝ := fun r ω => L μ σ φ (X r ω)
  let G : ℝ → ℝ := fun r => ∫ ω, b r ω ∂P
  have hG : Continuous G := by
    apply continuous_of_dominated (F := b) (bound := fun _ => C)
    · exact fun t => (hL.measurable.comp (hX t)).aestronglyMeasurable
    · exact fun t => ae_of_all _ fun ω => hC _
    · exact integrable_const _
    · filter_upwards [hpath] with ω hω using hL.comp hω
  have eval (ψ : ℝ → ℝ) (hψ : Continuous ψ) (t : ℝ) (ht : 0 ≤ t) :
      K S ψ t x = ∫ ω, ψ (X t ω) ∂P := by
    rw [K, ← law t ht, integral_map (hX t).aemeasurable hψ.aestronglyMeasurable]
  refine ⟨G, hG, fun r => probBound fun ω => hC _, fun t ht =>
    ⟨(eval _ hL t ht).symm, ?_⟩⟩
  have : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht]
    infer_instance
  have hi : Integrable (Function.uncurry b) ((volume.restrict (uIoc 0 t)).prod P) :=
    Integrable.of_bound (hL.measurable.comp hm).aestronglyMeasurable C
      (ae_of_all _ fun _ => hC _)
  have hi' : Integrable (fun ω => ∫ r in (0 : ℝ)..t, b r ω) P := by
    rw [uIoc_of_le ht] at hi
    simp_rw [intervalIntegral.integral_of_le ht]
    exact hi.integral_prod_right
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hj : Integrable (fun ω => φ (X t ω)) P :=
    Integrable.of_bound (hφ.continuous.measurable.comp (hX t)).aestronglyMeasurable
      D (ae_of_all _ fun _ => hD _)
  have he := (mart φ hφ hc).setIntegral_eq (i := 0) (j := ⟨t, ht⟩)
    zero_le (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same,
    sub_zero] at he
  change (∫ ω, φ (X 0 ω) ∂P) = ∫ ω, φ (X t ω) - (∫ r in (0 : ℝ)..t, b r ω) ∂P at he
  rw [integral_sub hj hi'] at he
  unfold G
  rw [eval φ hφ.continuous t ht, eval φ hφ.continuous 0 le_rfl,
    intervalIntegral_integral_swap (f := b) hi]
  exact (sub_eq_iff_eq_add.mp he.symm)


private lemma weak (hd : ItoDiffusion S μ σ) (ν : M) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => pair (S.U s ν) φ)
      (pair (S.U t ν) (L μ σ φ)) (Ici 0) t := by
  obtain ⟨hL, hsupp⟩ := testL hd hφ hc
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hL
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hm (r : ℝ) : StronglyMeasurable (K S φ r) :=
    hφ.continuous.stronglyMeasurable.integral_kernel
  have hi (r : ℝ) (hr : 0 ≤ r) : ν.Integrable (K S φ r) := by
    have := S.markov r hr
    exact Integrable.of_bound (hm r).aestronglyMeasurable D
      (ae_of_all _ fun x => probBound (P := S.p r x) hD)
  let q (r x : ℝ) := slope (fun s => K S φ s x) t r
  let l := 𝓝[Ici (0 : ℝ) \ {t}] t
  have mem : ∀ᶠ r in l, r ∈ Ici (0 : ℝ) \ {t} := self_mem_nhdsWithin
  have lim : Tendsto (fun r => pair ν (q r)) l (𝓝 (pair ν (K S (L μ σ φ) t))) := by
    unfold pair
    apply VectorMeasure.tendsto_integral_filter_of_norm_le_const
    · apply Eventually.of_forall
      intro r
      simp only [q, slope_def_module]
      exact ((hm r).sub (hm t) |>.const_smul (r - t)⁻¹).aestronglyMeasurable
    · refine ⟨C, ?_⟩
      filter_upwards [mem] with r hr
      apply ae_of_all
      intro x
      obtain ⟨G, hG, hb, he⟩ := dynkin hd hφ hc hC x
      have hne : r - t ≠ 0 := sub_ne_zero.mpr hr.2
      simp only [q, slope_def_module, (he r hr.1).2, (he t ht).2, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable 0 r)
          (hG.intervalIntegrable 0 t), norm_smul, norm_inv, Real.norm_eq_abs]
      rw [inv_mul_le_iff₀ (abs_pos.mpr hne), mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hb y)
    · apply ae_of_all
      intro x
      obtain ⟨G, hG, _, he⟩ := dynkin hd hφ hc hC x
      have hh := intervalIntegral.integral_hasDerivAt_right
        (hG.intervalIntegrable 0 t) hG.aestronglyMeasurable.stronglyMeasurableAtFilter
        hG.continuousAt
      change Tendsto (slope (fun s => K S φ s x) t) _ _
      rw [← (he t ht).1]
      exact hasDerivWithinAt_iff_tendsto_slope.mp
        ((hh.const_add (K S φ 0 x)).hasDerivWithinAt.congr
          (fun r hr => (he r hr).2) (he t ht).2)
  rw [S.action t ht ν _ hL.measurable ⟨C, hC⟩, hasDerivWithinAt_iff_tendsto_slope]
  apply lim.congr'
  filter_upwards [mem] with r hr
  simp only [q, slope_def_module, S.action r hr.1 ν φ hφ.continuous.measurable ⟨D, hD⟩,
    S.action t ht ν φ hφ.continuous.measurable ⟨D, hD⟩]
  unfold pair
  rw [VectorMeasure.integral_fun_smul, VectorMeasure.integral_fun_sub (hi r hr.1) (hi t ht)]
  rfl


private lemma tv_nonneg (ν : M) : 0 ≤ tv ν := measureReal_nonneg

private lemma adjoint (hd : ItoDiffusion S μ σ) {ν η : M} (ha : Generator S ν η)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    pair η φ = pair ν (L μ σ φ) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hi (ρ : M) : ρ.Integrable φ :=
    Integrable.of_bound hφ.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  let q := fun h : ℝ => h⁻¹ • (S.U h ν - ν)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have he : Tendsto (fun h => pair (q h - η) φ) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun h => VectorMeasure.norm_integral_le_of_norm_le_const
        (μ := q h - η) (f := φ) (B := B) (ae_of_all _ hC))
    simpa [tv] using (show Tendsto (fun h => tv (q h - η)) (𝓝[>] 0) (𝓝 0) from ha).const_mul
      (C * ‖B‖)
  have hw := (weak hd ν φ hφ hc 0 le_rfl).mono (Ioi_subset_Ici_self (a := 0))
  rw [S.initial] at hw
  have hw' := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hw
  refine tendsto_nhds_unique ?_ hw'
  have hl := he.add_const (pair η φ)
  rw [zero_add] at hl
  apply hl.congr'
  apply Eventually.of_forall
  intro h
  simp only [slope_def_module, S.initial, sub_zero, pair, q,
    VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _),
    VectorMeasure.integral_smul_vectorMeasure, sub_add_cancel]

private lemma tv_sub (a b : M) : tv (a - b) ≤ tv a + tv b := by
  unfold tv
  rw [← measureReal_add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_sub_le univ)

private lemma tv_scale (c : ℝ) (a : M) : tv (c • a) = ‖c‖ * tv a := by
  simp [tv, VectorMeasure.variation_smul]

private lemma triangle (a b c : M) : tv (a - c) ≤ tv (a - b) + tv (b - c) := by
  have h := tv_sub (a - b) (c - b)
  rw [sub_sub_sub_cancel_right, ← neg_sub b c] at h
  simpa only [tv, VectorMeasure.variation_neg] using h


private lemma domain_cont {ν η : M} (ha : Generator S ν η) :
    Tendsto (fun h => tv (S.U h ν - ν)) (𝓝[>] 0) (𝓝 0) := by
  let q := fun h : ℝ => h⁻¹ • (S.U h ν - ν)
  change Tendsto (fun h => tv (q h - η)) _ _ at ha
  apply squeeze_zero' (Eventually.of_forall fun h => tv_nonneg _)
    (g := fun h : ℝ => ‖h‖ * (tv (q h - η) + tv η))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have h₀ : h ≠ 0 := ne_of_gt hh
    have hb := triangle (q h) η 0
    simp only [sub_zero] at hb
    calc
      _ = tv (h • q h) := by rw [show h • q h = S.U h ν - ν from smul_inv_smul₀ h₀ _]
      _ ≤ _ := by rw [tv_scale]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).norm.mul (ha.add_const (tv η))

/-- The range of the generator also consists of continuity points at zero.
Approximate η by a fixed difference quotient of ν before letting h go to zero. -/
private lemma image_cont {ν η : M} (ha : Generator S ν η) :
    Tendsto (fun h => tv (S.U h η - η)) (𝓝[>] 0) (𝓝 0) := by
  let q := fun h : ℝ => h⁻¹ • (S.U h ν - ν)
  change Tendsto (fun h => tv (q h - η)) _ _ at ha
  have hν := domain_cont (S := S) (ν := ν) (η := η) ha
  apply tendsto_order.2
  refine ⟨fun b hb => Eventually.of_forall fun h => hb.trans_le (tv_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨d, hd, hq⟩ := (Eventually.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin)
    (ha.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  have hd' : 0 < d := hd
  have hl : Tendsto (fun h => ‖d⁻¹‖ * (tv (S.U h ν - ν) + tv (S.U h ν - ν)))
      (𝓝[>] 0) (𝓝 0) := by simpa using (hν.add hν).const_mul ‖d⁻¹‖
  filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds
      (show 0 < ε / 3 by positivity))] with h hh hb
  have hh' : 0 < h := hh
  have h1 : tv (S.U h η - S.U h (q d)) ≤ tv (q d - η) := by
    rw [← map_sub, ← neg_sub (q d) η, map_neg]
    simpa only [tv, VectorMeasure.variation_neg] using S.contract h hh'.le (q d - η)
  have h2 : tv (S.U h (q d) - q d) ≤
      ‖d⁻¹‖ * (tv (S.U h ν - ν) + tv (S.U h ν - ν)) := by
    have he : S.U h (q d) - q d = d⁻¹ • (S.U d (S.U h ν - ν) - (S.U h ν - ν)) := by
      unfold q
      rw [map_smul, map_sub, map_sub,
        ← S.compose h d hh'.le hd'.le, add_comm h d, S.compose d h hd'.le hh'.le]
      simp only [_root_.smul_sub]
      abel
    rw [he, tv_scale]
    exact mul_le_mul_of_nonneg_left ((tv_sub _ _).trans
      (add_le_add_left (S.contract d hd'.le _) _)) (norm_nonneg _)
  have h3 := triangle (S.U h η) (S.U h (q d)) η
  have h4 := triangle (S.U h (q d)) (q d) η
  change tv (q d - η) < ε / 3 at hq
  change ‖d⁻¹‖ * (tv (S.U h ν - ν) + tv (S.U h ν - ν)) < ε / 3 at hb
  linarith


private lemma cauchy {ν η : M} (ha : Generator S ν η) :
    Cauchy S ν (fun t => S.U t ν) (fun t => S.U t η) := by
  let q := fun h : ℝ => h⁻¹ • (S.U h ν - ν)
  change Tendsto (fun h => tv (q h - η)) _ _ at ha
  refine ⟨S.initial ν, ?_⟩
  intro t ht
  have hr : Tendsto (fun h => tv (h⁻¹ • (S.U (t + h) ν - S.U t ν) - S.U t η))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => tv_nonneg _) ?_ ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    rw [S.compose t h ht hpos.le, ← map_sub, ← map_smul, ← map_sub]
    exact S.contract t ht _
  refine ⟨hr.congr' ?_, hr, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [add_comm, S.compose h t (le_of_lt hh) ht]
  intro ht'
  have hi := image_cont (S := S) (ν := ν) (η := η) ha
  have hl := ha.add hi
  rw [zero_add] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => tv_nonneg _) ?_ hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')] with h hh hlt
  have a : 0 ≤ t - h := sub_nonneg.mpr (le_of_lt hlt)
  have b : 0 ≤ h := le_of_lt hh
  have eq (ρ : M) : S.U t ρ = S.U (t - h) (S.U h ρ) := by
    rw [← S.compose _ _ a b, sub_add_cancel]
  rw [eq ν, eq η, ← map_sub, ← map_smul, ← map_sub]
  refine (S.contract _ a _).trans ((triangle (q h) η (S.U h η)).trans ?_)
  rw [← neg_sub (S.U h η) η]
  simp only [tv, VectorMeasure.variation_neg, le_refl]

private lemma obstruction (S : Evolution) (x : ℝ)
    (hx : ∀ t : ℝ, 0 < t → S.p t x {x} = 0) :
    let δ := (Measure.dirac x).toSignedMeasure
    ¬ Tendsto (fun t => tv (S.U t δ - δ)) (𝓝[>] 0) (𝓝 0) := by
  intro δ h
  obtain ⟨t, ht, hl⟩ := (Eventually.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin)
    (h.eventually (gt_mem_nhds zero_lt_one))).exists
  have ht' : 0 < t := ht
  let f := ({x} : Set ℝ).indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet ({x} : Set ℝ) := measurableSet_singleton _
  have hf : ∀ y, ‖f y‖ ≤ 1 := by
    intro y
    by_cases hy : y = x <;> simp [f, hy]
  have ev (ρ : M) : pair ρ f = ρ {x} := by
    unfold pair f
    rw [VectorMeasure.integral_indicator_const _ hs]
    simp
  have hu : S.U t δ {x} = 0 := by
    rw [← ev, S.action _ ht'.le _ _ (measurable_const.indicator hs) ⟨1, hf⟩]
    unfold pair δ
    rw [VectorMeasure.integral_toSignedMeasure, integral_dirac]
    rw [integral_indicator hs, setIntegral_const]
    simp [measureReal_def, hx t ht']
  have he : δ {x} = 1 := by
    rw [← ev]
    simp [pair, δ, f]
  have hb := (SignedMeasure.norm_le_totalVariation (S.U t δ - δ) {x}).trans
    (measureReal_mono (subset_univ _))
  rw [SignedMeasure.totalVariation_eq_variation, sub_apply, hu, he] at hb
  exact (not_le.mpr hl) (by simpa [tv] using hb)


private lemma ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport u) :
    (∫ x, deriv u x * v x) = -(∫ x, u x * deriv v x) := by
  symm
  rw [neg_eq_iff_eq_neg]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hv.differentiable one_ne_zero x).hasDerivAt)
    ((hu.continuous.mul (hv.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hc.mul_right)
    (((hu.continuous_deriv le_rfl).mul hv.continuous).integrable_of_hasCompactSupport
      hc.deriv.mul_right)
    ((hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_right)

private lemma dual {f : ℝ → ℝ} (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 2 σ)
    (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Continuous (forward μ σ f) ∧
    (∫ x, L μ σ φ x * f x) = ∫ x, φ x * forward μ σ f x := by
  let a := fun x => μ x * f x
  let b := fun x => σ x ^ 2 / 2 * f x
  have ha : ContDiff ℝ 1 a := hμ.mul (hf.of_le (by decide))
  have hb : ContDiff ℝ 2 b := ((hσ.pow 2).div_const 2).mul hf
  have hb' : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have hp : ContDiff ℝ 1 φ := hφ.of_le (by decide)
  have hp' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  refine ⟨(ha.continuous_deriv le_rfl).neg.add (hb'.continuous_deriv le_rfl), ?_⟩
  have hleft (x : ℝ) : L μ σ φ x * f x =
      deriv φ x * a x + deriv (deriv φ) x * b x := by
    unfold L a b
    ring
  have hright (x : ℝ) : φ x * forward μ σ f x =
      -(φ x * deriv a x) + φ x * deriv (deriv b) x := by
    change φ x * (-deriv a x + deriv (deriv b) x) = _
    ring
  simp_rw [hleft, hright]
  rw [integral_add (f := fun x => deriv φ x * a x) (g := fun x => deriv (deriv φ) x * b x)
      ((hp'.continuous.mul ha.continuous).integrable_of_hasCompactSupport hc.deriv.mul_right)
      (((hp'.continuous_deriv le_rfl).mul hb.continuous).integrable_of_hasCompactSupport
        hc.deriv.deriv.mul_right),
    integral_add (f := fun x => -(φ x * deriv a x)) (g := fun x => φ x * deriv (deriv b) x)
      ((hp.continuous.mul (ha.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        hc.mul_right).neg
      ((hp.continuous.mul (hb'.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        hc.mul_right),
    integral_neg, ibp hp ha hc, ibp hp' (hb.of_le (by decide)) hc.deriv, ibp hp hb' hc,
    neg_neg]


open scoped ContDiff in
private lemma separate {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x, φ x * u x) = ∫ x, φ x * v x) : u = v := by
  apply Measure.eq_of_ae_eq (μ := volume) _ hu hv
  exact ae_eq_of_integral_contDiff_smul_eq hu.locallyIntegrable hv.locallyIntegrable
    (fun φ hp hc => h φ (contDiff_infty.mp hp 2) hc)


private lemma forward_cont {f : ℝ → ℝ} (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 2 σ)
    (hf : ContDiff ℝ 2 f) : Continuous (forward μ σ f) :=
  (dual (φ := fun _ => 0) hμ hσ hf contDiff_const HasCompactSupport.zero).1

/-- A compact rectangle gives a uniform bound on the derivative of the
density wherever the test is nonzero. This also treats t = 0. -/
private lemma differentiate {f d : ℝ → ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → Continuous (f t))
    (hd : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => f s x) (d t x) (Ici 0) t)
    (hj : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Ici 0 ×ˢ univ))
    (hp : Continuous φ) (hc : HasCompactSupport φ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, φ x * f s x) (∫ x, φ x * d t x) (Ici 0) t := by
  let F := fun s x => φ x * f s x
  have hi (s : ℝ) (hs : 0 ≤ s) : Integrable (F s) :=
    (hp.mul (hf s hs)).integrable_of_hasCompactSupport hc.mul_right
  have hD (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
      HasDerivWithinAt (fun r => F r x) (φ x * d s x) (Ici 0) s :=
    (hd s hs x).const_mul (φ x)
  have sub : Icc 0 (t + 1) ×ˢ tsupport φ ⊆ Ici 0 ×ˢ (univ : Set ℝ) :=
    fun _ h => ⟨h.1.1, trivial⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (show IsCompact (tsupport φ) from hc)
    ).exists_bound_of_continuousOn (hj.mono sub)
  let q (s x : ℝ) := slope (fun r => F r x) t s
  let l := 𝓝[Ici (0 : ℝ) \ {t}] t
  have mem : ∀ᶠ s in l, s ∈ Ici (0 : ℝ) \ {t} := self_mem_nhdsWithin
  have hl : Tendsto (fun s => ∫ x, q s x) l (𝓝 (∫ x, φ x * d t x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * C) ?_ ?_
      ((hp.integrable_of_hasCompactSupport hc).norm.mul_const C) ?_
    · filter_upwards [mem] with s hs
      exact ((hi s hs.1).sub (hi t ht)).aestronglyMeasurable.const_smul (s - t)⁻¹
    · have near : ∀ᶠ s in l, s < t + 1 :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : t < t + 1))
      filter_upwards [mem, near] with s hs hs'
      apply ae_of_all
      intro x
      have hb (r : ℝ) (hr : r ∈ Icc 0 (t + 1)) : ‖φ x * d r x‖ ≤ ‖φ x‖ * C := by
        by_cases hx : φ x = 0
        · simp [hx]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (r, x) ⟨hr, subset_tsupport φ hx⟩) (norm_nonneg _)
      have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F r x) (f' := fun r => φ x * d r x)
        (fun r hr => (hD r hr.1 x).mono Icc_subset_Ici_self)
        hb (convex_Icc _ _) ⟨ht, by linarith⟩ ⟨hs.1, hs'.le⟩
      have hn : s - t ≠ 0 := sub_ne_zero.mpr hs.2
      unfold q
      rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hn),
        mul_comm]
      exact he
    · exact ae_of_all _ fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hD t ht x)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hl.congr'
  filter_upwards [mem] with s hs
  simp only [q, slope_def_module, integral_smul, integral_sub (hi s hs.1) (hi t ht)]
  rfl

end
end OMA.S_mo_127161_c2

open OMA.S_mo_127161_c2

theorem OMA.solution : type_of% @OMA.S_mo_127161_c2.main := by
  intro S μ σ hd
  refine ⟨weak hd, fun ν η ha => ⟨cauchy ha, adjoint hd ha, ?_⟩, ?_, ?_⟩
  · intro f hf hμ hσ hs φ hp hc
    obtain ⟨hL, hcL⟩ := testL hd hp hc
    rw [adjoint hd ha φ hp hc, hf.2.2.2 _ hL hcL]
    exact (dual hμ hσ hs hp hc).2
  · intro ν g f d hg hl hμ hσ hspace htime hj
    have hf (s : ℝ) (hs : 0 ≤ s) := (hl s hs).1
    constructor
    · have h0 := hl 0 le_rfl
      rw [S.initial] at h0
      exact separate h0.1 hg.1 fun φ hp hc =>
        (h0.2.2.2 φ hp.continuous hc).symm.trans (hg.2.2.2 φ hp.continuous hc)
    intro t ht x
    have hdt : Continuous (d t) := by
      rw [← continuousOn_univ]
      exact hj.comp (f := fun y => (t, y)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨ht, trivial⟩)
    have heq : d t = forward μ σ (f t) := by
      apply separate hdt (forward_cont hμ hσ (hspace t ht))
      intro φ hp hc
      have hw := weak hd ν φ hp hc t ht
      obtain ⟨hL, hcL⟩ := testL hd hp hc
      rw [(hl t ht).2.2.2 _ hL hcL, (dual hμ hσ (hspace t ht) hp hc).2] at hw
      have h' : HasDerivWithinAt (fun s => ∫ y, φ y * f s y)
          (∫ y, φ y * forward μ σ (f t) y) (Ici 0) t :=
        hw.congr (fun s hs => ((hl s hs).2.2.2 φ hp.continuous hc).symm)
          ((hl t ht).2.2.2 φ hp.continuous hc).symm
      have hu := uniqueDiffOn_Ici 0 t ht
      exact ((differentiate hf htime hj hp.continuous hc t ht).derivWithin hu).symm.trans
        (h'.derivWithin hu)
    rw [← heq]
    exact htime t ht x
  · intro x hx
    exact ⟨obstruction S x hx, fun ⟨_, ha⟩ => obstruction S x hx (domain_cont ha)⟩
