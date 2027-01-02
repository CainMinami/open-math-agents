import OMAStatements.S_mo_187460_c2

open MeasureTheory Set Real
open scoped ENNReal

namespace OMA.S_mo_187460_c2

private lemma width_pos (x : ℝ) : 0 < w x := by unfold w; positivity

private lemma width_le_one (x : ℝ) : w x ≤ 1 := by
  unfold w
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

private lemma width_cont : Continuous w :=
  (continuous_const.add (continuous_id.pow 2)).inv₀ (fun x => by
    change (1 : ℝ) + x ^ 2 ≠ 0
    positivity)

private lemma width_integrable : Integrable w := integrable_inv_one_add_sq

private lemma width_deriv (x : ℝ) : deriv w x = -(2 * x) / (1 + x ^ 2) ^ 2 := by
  have h := (((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)).inv
    (by positivity : 1 + x ^ 2 ≠ 0)
  change deriv ((fun y : ℝ => 1 + y ^ 2)⁻¹) x = _
  simpa using h.deriv

private lemma width_le_area (x : ℝ) : w x ≤ areaFactor x :=
  le_mul_of_one_le_right (width_pos x).le (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (deriv w x)]))

private lemma area_cont : Continuous areaFactor := by
  unfold areaFactor
  simp only [width_deriv]
  apply width_cont.mul
  fun_prop (disch := intros; positivity)

private lemma area_integrable : Integrable areaFactor := by
  apply (width_integrable.mul_const 2).mono' area_cont.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos ((width_pos x).trans_le (width_le_area x))]
  apply mul_le_mul_of_nonneg_left _ (width_pos x).le
  have h : |deriv w x| ≤ 1 := by
    rw [width_deriv, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1+x^2)^2),
      div_le_iff₀ (by positivity), one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1), sq_nonneg (x^2)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · nlinarith [sq_le_sq.mpr (show |deriv w x| ≤ |(1:ℝ)| by simpa)]

private lemma horn_open : IsOpen horn := by
  have a : Continuous (fun p : Point => p.1.1) := by fun_prop
  have b : Continuous (fun p : Point => p.1.2) := by fun_prop
  have c : Continuous (fun p : Point => p.2) := by fun_prop
  exact ((isOpen_lt continuous_const b).inter (isOpen_lt b (width_cont.comp a))).inter
    ((isOpen_lt continuous_const c).inter (isOpen_lt c (width_cont.comp a)))

private lemma horn_point (x : ℝ) : ((x, w x / 2), w x / 2) ∈ horn := by
  have h : w x / 2 ∈ Ioo 0 (w x) := ⟨half_pos (width_pos x), half_lt_self (width_pos x)⟩
  exact ⟨h,h⟩

private def strip : Set Point :=
  (univ ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1

/- 沿两个横向坐标同时缩放，把域拉直为凸的无限长方柱。 -/
private noncomputable def straighten : Point ≃ₜ Point where
  toFun p := ((p.1.1, p.1.2 / w p.1.1), p.2 / w p.1.1)
  invFun p := ((p.1.1, p.1.2 * w p.1.1), p.2 * w p.1.1)
  left_inv p := by simp [div_mul_cancel₀ _ (width_pos _).ne']
  right_inv p := by simp [mul_div_cancel_right₀ _ (width_pos _).ne']
  continuous_toFun := by
    have h : Continuous (fun p : Point => w p.1.1) := width_cont.comp (by fun_prop)
    fun_prop (disch := intros; exact (width_pos _).ne')
  continuous_invFun := by
    have h : Continuous (fun p : Point => w p.1.1) := width_cont.comp (by fun_prop)
    fun_prop

private lemma horn_eq : horn = straighten ⁻¹' strip := by
  ext p
  change (_ ∈ Ioo 0 (w p.1.1) ∧ _ ∈ Ioo 0 (w p.1.1)) ↔
    (p.1.1 ∈ (univ : Set ℝ) ∧ p.1.2 / w p.1.1 ∈ Ioo 0 1) ∧ p.2 / w p.1.1 ∈ Ioo 0 1
  simp [mem_Ioo, div_lt_iff₀ (width_pos _), lt_div_iff₀ (width_pos _)]

private lemma horn_simple : IsSimplyConnected horn := by
  rw [horn_eq, Homeomorph.isSimplyConnected_preimage]
  have hc : Convex ℝ strip :=
    (convex_univ.prod (convex_Ioo _ _)).prod (convex_Ioo _ _)
  have hn : strip.Nonempty := ⟨((0,1/2),1/2), by norm_num [strip]⟩
  let := hc.contractibleSpace hn
  unfold IsSimplyConnected
  infer_instance

private lemma mem_boundary (x y z : ℝ) :
    ((x,y),z) ∈ frontier horn ↔
      y ∈ Icc 0 (w x) ∧ z ∈ Icc 0 (w x) ∧
      (y = 0 ∨ y = w x ∨ z = 0 ∨ z = w x) := by
  have hc : ((x,y),z) ∈ closure horn ↔ y ∈ Icc 0 (w x) ∧ z ∈ Icc 0 (w x) := by
    rw [horn_eq, ← Homeomorph.preimage_closure]
    unfold strip
    rw [closure_prod_eq, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    change ((x ∈ (univ : Set ℝ) ∧ y / w x ∈ Icc 0 1) ∧ z / w x ∈ Icc 0 1) ↔ _
    simp [mem_Icc, le_div_iff₀ (width_pos _), div_le_iff₀ (width_pos _)]
  rw [frontier, horn_open.interior_eq, mem_sdiff, hc]
  change (_ ∧ _) ∧ ¬ (y ∈ Ioo 0 (w x) ∧ z ∈ Ioo 0 (w x)) ↔ _
  simp only [mem_Icc, mem_Ioo]
  grind

private lemma on_face {d : ℝ → ℝ} {F : ℝ × ℝ → Point} (hc : Continuous F)
    (h : ∀ x t, t ∈ Ioo (0:ℝ) 1 → F (x,t) ∈ frontier horn) :
    ∀ᵐ p ∂face d F, p ∈ frontier horn := by
  unfold face
  apply (ae_map_iff (p := fun p => p ∈ frontier horn)
    hc.measurable.aemeasurable isClosed_frontier.measurableSet).mpr
  apply (Measure.ae_prod_iff_ae_ae (p := fun p => F p ∈ frontier horn)
    (hc.measurable isClosed_frontier.measurableSet)).mpr
  filter_upwards with x
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact h x t ht

private lemma surface_boundary : surface.restrict (frontier horn) = surface := by
  apply Measure.restrict_eq_self_of_ae_mem
  unfold surface
  simp only [ae_add_measure_iff]
  have hw : Continuous w := width_cont
  have h (x t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : w x * t ∈ Icc 0 (w x) :=
    ⟨mul_nonneg (width_pos x).le ht.1.le, mul_le_of_le_one_right (width_pos x).le ht.2.le⟩
  refine ⟨⟨on_face (by fun_prop) ?_, on_face (by fun_prop) ?_⟩,
    ⟨on_face (by fun_prop) ?_, on_face (by fun_prop) ?_⟩⟩
  all_goals
    intro x t ht
    simp [mem_boundary, h x t ht, (width_pos x).le]

private lemma horn_unbounded : ¬ Bornology.IsBounded horn := by
  intro h
  obtain ⟨C,hC⟩ := h.exists_norm_le
  have h' := hC _ (horn_point (C+1))
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h'
  linarith [le_abs_self (C+1), h'.1.1]

private lemma horn_finite : volume horn < ∞ := by
  let s := regionBetween (0 : ℝ → ℝ) w univ
  have hs : volume s < ∞ := by
    rw [Measure.volume_eq_prod]
    unfold s
    rw [volume_regionBetween_eq_integral (integrable_zero _ _ _).integrableOn
      width_integrable.integrableOn MeasurableSet.univ (fun x _ => (width_pos x).le)]
    exact ENNReal.ofReal_lt_top
  have hsub : horn ⊆ s ×ˢ Ioo (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨mem_univ _, hp.1⟩, hp.2.1, hp.2.2.trans_le (width_le_one _)⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_lt_top hs ENNReal.ofReal_lt_top

private lemma finite_density {d : ℝ → ℝ} (hd : Integrable d) :
    IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (d x))) := by
  apply isFiniteMeasure_withDensity
  exact (lt_of_le_of_lt (lintegral_mono (fun x => Real.ofReal_le_enorm (d x))) hd.hasFiniteIntegral).ne

private lemma finite_face {d : ℝ → ℝ} (hd : Integrable d) (F : ℝ × ℝ → Point) :
    IsFiniteMeasure (face d F) := by
  let := finite_density hd
  unfold face
  infer_instance

private lemma finite_surface : IsFiniteMeasure surface := by
  have h₁ : ∀ F, IsFiniteMeasure (face w F) := finite_face width_integrable
  have h₂ : ∀ F, IsFiniteMeasure (face areaFactor F) := finite_face area_integrable
  unfold surface
  infer_instance

private lemma face_int {d : ℝ → ℝ} (hd : Integrable d) (hc : Continuous d)
    (hp : ∀ x, 0 ≤ d x) {F : ℝ × ℝ → Point} (hF : Continuous F)
    (hx : ∀ p, (F p).1.1 = p.1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p, f p.1.1 ∂face d F) = ∫ x, d x * f x := by
  let := finite_density hd
  unfold face
  have hfc : Continuous (fun p : Point => f p.1.1) := hf.comp (continuous_fst.comp continuous_fst)
  rw [integral_map hF.measurable.aemeasurable hfc.aestronglyMeasurable]
  simp only [hx]
  rw [integral_fun_fst, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (hp _)]

/- 对只依赖轴向坐标的函数，把曲面积分化为四个一维积分。 -/
private lemma surface_int {f : ℝ → ℝ} (hf : Continuous f)
    (hi : Integrable (fun p : Point => f p.1.1) surface) :
    (∫ p, f p.1.1 ∂surface) =
      ((∫ x, w x * f x) + (∫ x, w x * f x)) +
      ((∫ x, areaFactor x * f x) + (∫ x, areaFactor x * f x)) := by
  have h := hi.left_of_add_measure
  have k := hi.right_of_add_measure
  unfold surface
  rw [integral_add_measure h k,
      integral_add_measure h.left_of_add_measure h.right_of_add_measure,
      integral_add_measure k.left_of_add_measure k.right_of_add_measure]
  have hw : Continuous w := width_cont
  congr 2
  · exact face_int width_integrable width_cont (fun x => (width_pos x).le) (by fun_prop) (fun _ => rfl) hf
  · exact face_int width_integrable width_cont (fun x => (width_pos x).le) (by fun_prop) (fun _ => rfl) hf
  · exact face_int area_integrable area_cont (fun x => (width_pos x).le.trans (width_le_area x)) (by fun_prop) (fun _ => rfl) hf
  · exact face_int area_integrable area_cont (fun x => (width_pos x).le.trans (width_le_area x)) (by fun_prop) (fun _ => rfl) hf

private lemma surface_pos : 0 < surface univ := by
  let := finite_surface
  have h := surface_int (f := fun _ => 1) continuous_const (integrable_const _)
  have h₁ := integral_pos_of_integrable_nonneg_nonzero width_cont width_integrable (fun x => (width_pos x).le) (width_pos 0).ne'
  have h₂ := integral_nonneg (μ := volume) (f := areaFactor) (fun x => (width_pos x).le.trans (width_le_area x))
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  exact ENNReal.toReal_pos_iff.mp (by linarith : 0 < (surface univ).toReal) |>.1

/- 轴向奇函数的导数绝对值至多为 1。每个固定尺度下函数有界。 -/
private noncomputable def profile (R x : ℝ) := R * arctan (x / R)

private lemma profile_cont (R : ℝ) : Continuous (profile R) :=
  continuous_const.mul (continuous_arctan.comp (continuous_id.div_const R))

private lemma profile_bound {R : ℝ} (hR : 0 < R) (x : ℝ) :
    ‖profile R x‖ ≤ R * (π / 2) := by
  rw [profile, norm_mul, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left (by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩) hR.le

private lemma profile_sq_bound {R : ℝ} (hR : 0 < R) (x : ℝ) :
    ‖profile R x ^ 2‖ ≤ (R * (π / 2)) ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (profile_bound hR x) _

private lemma profile_int {μ : Measure Point} [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : Point => profile R p.1.1) μ ∧
    Integrable (fun p : Point => profile R p.1.1 ^ 2) μ := by
  have h : Continuous (fun p : Point => profile R p.1.1) := (profile_cont R).comp (by fun_prop)
  exact ⟨(integrable_const _).mono' h.aestronglyMeasurable
    (ae_of_all _ fun p => profile_bound hR p.1.1),
    (integrable_const _).mono' (h.pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => profile_sq_bound hR p.1.1)⟩

private lemma odd_zero {d : ℝ → ℝ} (hd : ∀ x, d (-x) = d x) (R : ℝ) :
    (∫ x, d x * profile R x) = 0 := by
  have e : ∀ x, d (-x) * profile R (-x) = -(d x * profile R x) := by
    intro x
    simp [hd, profile, neg_div, arctan_neg]
  have h := integral_neg_eq_self (fun x => d x * profile R x) volume
  simp only [e, integral_neg] at h
  linarith

private lemma mean_zero {R : ℝ} (hR : 0 < R) :
    (∫ p, profile R p.1.1 ∂surface) = 0 := by
  let := finite_surface
  have hw : ∀ x, w (-x) = w x := by intro x; simp [w]
  have ha : ∀ x, areaFactor (-x) = areaFactor x := by
    intro x
    simp [areaFactor, hw, width_deriv, div_pow]
  rw [surface_int (profile_cont R) (profile_int hR).1, odd_zero hw, odd_zero ha]
  norm_num

private lemma profile_deriv {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (profile R) (w (x / R)) x := by
  have h := ((hasDerivAt_arctan' (x/R)).comp x ((hasDerivAt_id' x).div_const R)).const_mul R
  have e : w (x/R) = R * ((1 + (x/R)^2)⁻¹ * (1/R)) := by
    unfold w
    field_simp
  rw [e]
  exact h

private noncomputable def axis : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)

private lemma grad_eq {R : ℝ} (hR : 0 < R) (p : Point) :
    gradSq (fun q => profile R q.1.1) p = w (p.1.1 / R) ^ 2 := by
  have h : HasFDerivAt (fun q : Point => profile R q.1.1)
      (w (p.1.1 / R) • axis) p :=
    (profile_deriv hR (axis p)).comp_hasFDerivAt p axis.hasFDerivAt
  unfold gradSq
  rw [h.fderiv]
  simp [axis]

private lemma smooth_profile (R : ℝ) : ContDiff ℝ 1 (fun p : Point => profile R p.1.1) := by
  apply contDiff_const.mul
  exact contDiff_arctan.comp ((axis.contDiff).div_const R)

/- 只取一个平面上 R ≤ x ≤ 2R 的部分就能得到随 R 线性增长的下界。 -/
private lemma strip_lower {R x : ℝ} (hR : 1 ≤ R) (hx : x ∈ Icc R (2*R)) :
    1 / 20 ≤ w x * profile R x ^ 2 := by
  have hr : 0 < R := by linarith
  have ha : 1 / 2 ≤ arctan (x / R) := by
    have h := arctan_mono ((one_le_div hr).mpr hx.1)
    rw [arctan_one] at h
    linarith [pi_gt_three]
  have hb : (R * (1 / 2)) ^ 2 ≤ profile R x ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ha hr.le) _
  have hc : x ^ 2 ≤ (2*R) ^ 2 := pow_le_pow_left₀ (hr.le.trans hx.1) hx.2 _
  rw [w, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (R-1)]

private lemma boundary_lower {R : ℝ} (hR : 1 ≤ R) :
    R / 20 ≤ ∫ p, profile R p.1.1 ^ 2 ∂surface := by
  let := finite_surface
  have hr : 0 < R := by linarith
  have h := width_integrable.mul_bdd ((profile_cont R).pow 2).aestronglyMeasurable
    (ae_of_all _ (profile_sq_bound hr))
  have hw : ∀ x, 0 ≤ w x * profile R x ^ 2 :=
    fun x => mul_nonneg (width_pos x).le (sq_nonneg _)
  have ha : 0 ≤ ∫ x, areaFactor x * profile R x ^ 2 := by
    apply integral_nonneg
    exact fun x => mul_nonneg ((width_pos x).le.trans (width_le_area x)) (sq_nonneg _)
  have hl : R / 20 ≤ ∫ x, w x * profile R x ^ 2 := by
    calc
      R / 20 = ∫ _ in Icc R (2*R), (1 / 20 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      _ ≤ ∫ x in Icc R (2*R), w x * profile R x ^ 2 :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          h.integrableOn measurableSet_Icc (fun _ hx => strip_lower hR hx)
      _ ≤ _ := setIntegral_le_integral h (ae_of_all _ hw)
  rw [surface_int (f := fun x => profile R x ^ 2) ((profile_cont R).pow 2) (profile_int hr).2]
  linarith

private lemma energy_bound {R : ℝ} (hr : 0 < R) :
    IntegrableOn (gradSq (fun p => profile R p.1.1)) horn ∧
    (∫ p in horn, gradSq (fun q => profile R q.1.1) p) ≤ volume.real horn := by
  let : IsFiniteMeasure (volume.restrict horn) := isFiniteMeasure_restrict.mpr horn_finite.ne
  have e := funext (grad_eq hr)
  rw [e]
  have hc : Continuous (fun p : Point => w (p.1.1 / R) ^ 2) := (width_cont.comp (by fun_prop)).pow 2
  have hle : ∀ p : Point, w (p.1.1 / R) ^ 2 ≤ 1 := by
    intro p
    simpa using pow_le_pow_left₀ (width_pos (p.1.1 / R)).le (width_le_one _) 2
  have hi : IntegrableOn (fun p : Point => w (p.1.1 / R) ^ 2) horn := by
    apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle p
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ in horn, (1:ℝ) := integral_mono hi (integrable_const _) hle
    _ = volume.real horn := by simp

end OMA.S_mo_187460_c2

open OMA.S_mo_187460_c2

theorem OMA.solution : type_of% @OMA.S_mo_187460_c2.main := by
  let := finite_surface
  let : IsFiniteMeasure (volume.restrict horn) := isFiniteMeasure_restrict.mpr horn_finite.ne
  have hs : surface (frontier horn) = surface univ := by
    simpa only [Measure.restrict_apply_univ] using
      congrArg (fun μ : Measure Point => μ univ) surface_boundary
  rw [hs]
  refine ⟨horn_open, horn_simple, horn_unbounded,
    horn_open.measure_pos volume ⟨_, horn_point 0⟩, horn_finite,
    surface_pos, measure_lt_top _ _, ?_⟩
  intro C
  simp only [IntegrableOn, surface_boundary]
  let R := 20 * (|C| * volume.real horn + 1)
  have hR : 1 ≤ R := by
    have h := mul_nonneg (abs_nonneg C) (measureReal_nonneg (μ := volume) (s := horn))
    unfold R
    linarith
  have hr : 0 < R := by linarith
  let u : Point → ℝ := fun p => profile R p.1.1
  refine ⟨u, smooth_profile R, (profile_int hr).2, (energy_bound hr).1,
    (profile_int hr).1, (profile_int hr).2, mean_zero hr, ?_⟩
  have he : 0 ≤ ∫ p in horn, gradSq u p := by
    apply integral_nonneg
    intro p
    unfold gradSq
    positivity
  calc
    _ ≤ |C| * volume.real horn :=
      mul_le_mul (le_abs_self C) (energy_bound hr).2 he (abs_nonneg C)
    _ < R / 20 := by unfold R; linarith
    _ ≤ _ := boundary_lower hR
