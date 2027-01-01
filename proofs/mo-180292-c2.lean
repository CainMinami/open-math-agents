import OMAStatements.S_mo_180292_c2

open MeasureTheory Set OMA.S_mo_180292_c2
open scoped Interval

namespace WeightedInterval

variable {a b : ℝ} {f g k : ℝ → ℝ}

private lemma parts {q Q : ℝ → ℝ} (hg : IntervalIntegrable g volume b a)
    (hQ : AbsolutelyContinuousOnInterval Q b a)
    (hq : ∀ᵐ x, x ∈ uIcc b a → HasDerivAt Q (q x) x) :
    (∫ x in b..a, (∫ t in a..x, g t) * q x) =
      -(∫ t in a..b, g t) * Q b - ∫ x in b..a, g x * Q x := by
  have hG := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have h := hG.integral_mul_deriv_eq_deriv_mul hQ
  simp only [intervalIntegral.integral_same, zero_mul, zero_sub, neg_mul] at h ⊢
  refine Eq.trans ?_ (h.trans ?_)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [hq] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx')).deriv]
  · congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx') a (by simp)).deriv]

private lemma constant_of_tests (hba : b < a) (hf : IntervalIntegrable f volume b a)
    (ht : ∀ q : ℝ → ℝ, Continuous q → (∫ t in b..a, q t) = 0 →
      (∫ x in b..a, f x * q x) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioc b a), f x = c := by
  let c := (∫ x in b..a, f x) / (a-b)
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hf.1.locallyIntegrable
    (integrable_const c).locallyIntegrable ?_⟩
  intro p hp _
  let m := (∫ x in b..a, p x) / (a-b)
  have hn := sub_ne_zero.mpr hba.ne'
  have hz : (∫ x in b..a, p x - m) = 0 := by
    rw [intervalIntegral.integral_sub (hp.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    unfold m
    field_simp
    ring
  have h := ht (fun x => p x - m) (hp.continuous.sub continuous_const) hz
  simp_rw [mul_sub] at h
  rw [intervalIntegral.integral_sub (hf.mul_continuousOn hp.continuous.continuousOn)
    (hf.mul_const _), intervalIntegral.integral_mul_const] at h
  simp only [smul_eq_mul, ← intervalIntegral.integral_of_le hba.le]
  rw [intervalIntegral.integral_mul_const]
  simp_rw [mul_comm (p _) (f _)]
  rw [sub_eq_zero.mp h]
  unfold m c
  ring

private lemma local_primitive (h : WeakDeriv a f g) (hb : b ∈ Ioo 0 a) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioc b a), f x = c + ∫ t in a..x, g t := by
  obtain ⟨hf, hg, hw⟩ := h b hb
  have hG := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  suffices ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioc b a), f x - (∫ t in a..x, g t) = c by
    obtain ⟨c,hc⟩ := this
    exact ⟨c, hc.mono fun x hx => sub_eq_iff_eq_add.mp hx⟩
  apply constant_of_tests hb.2 (hf.sub hG.continuousOn.intervalIntegrable)
  intro q hq hz
  have hi := hq.intervalIntegrable b a (μ := volume)
  have hQ := hi.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)
  have hp := parts (q := q) hg hQ (by
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
    exact hx hx' b (by simp))
  simp only [intervalIntegral.integral_same, mul_zero, zero_sub] at hp
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hf.mul_continuousOn hq.continuousOn)
    (hG.continuousOn.intervalIntegrable.mul_continuousOn hq.continuousOn),
    hw q hq hz, hp, sub_self]

/- Fix the additive constant on one interval, then use a countable cover. -/
private lemma primitive (ha : 0 < a) (h : WeakDeriv a f g) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 a), f x = c + ∫ t in a..x, g t := by
  obtain ⟨c,hc⟩ := local_primitive h (b := a/2) ⟨by linarith, by linarith⟩
  have same (b : ℝ) (hb : b ∈ Ioo 0 a) :
      ∀ᵐ x ∂volume.restrict (Ioc b a), f x = c + ∫ t in a..x, g t := by
    obtain ⟨d,hd⟩ := local_primitive h hb
    have hm : max b (a/2) < a := max_lt hb.2 (by linarith)
    have hn : volume (Ioc (max b (a/2)) a) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hm)).ne'
    obtain ⟨x,_,hx,hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
      ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (le_max_right _ _)) hc).and
       (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (le_max_left _ _)) hd))
    have : c = d := add_right_cancel (hx.symm.trans hy)
    rwa [this]
  have hall : ∀ᵐ x : ℝ, ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 a →
      x ∈ Ioc (r : ℝ) a → f x = c + ∫ t in a..x, g t := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : (r : ℝ) ∈ Ioo 0 a
    · exact (ae_imp_of_ae_restrict (same r hr)).mono fun x hx _ => hx
    · exact .of_forall fun x hx => (hr hx).elim
  refine ⟨c, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [hall] with x hx hxa
  obtain ⟨r,hr,hxr⟩ := exists_rat_btwn hxa.1
  exact hx r ⟨hr,hxr.trans hxa.2⟩ ⟨hxr,hxa.2.le⟩

private lemma twice (ha : 0 < a) (hf : WeakDeriv a f g) (hg : WeakDeriv a g k) :
    ∃ u v : ℝ, (∀ᵐ x ∂volume.restrict (Ioo 0 a), g x = v - ∫ t in x..a, k t) ∧
      ∀ᵐ x ∂volume.restrict (Ioo 0 a),
        f x = u + x*v + ∫ t in x..a, (t-x) * k t := by
  obtain ⟨c,hc⟩ := primitive ha hf
  obtain ⟨v,hv⟩ := primitive ha hg
  refine ⟨c-a*v, v, ?_, ?_⟩
  · filter_upwards [hv] with x hx
    rw [hx, intervalIntegral.integral_symm x a, sub_eq_add_neg]
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with x hx hxa
  have hk := (hg x hxa).2.1
  have hK := hk.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) x a :=
    contDiff_id.contDiffOn.absolutelyContinuousOnInterval
  have hp := parts (q := fun _ => 1) hk hid (.of_forall fun t _ => hasDerivAt_id' t)
  simp only [mul_one] at hp
  have he : (∫ t in x..a, g t) = ∫ t in x..a, v + ∫ s in a..t, k s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hxa.2.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hxa.1.le) hv
  rw [hx, intervalIntegral.integral_symm (f := g) x a, he,
    intervalIntegral.integral_add intervalIntegrable_const hK.continuousOn.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, hp, intervalIntegral.integral_symm (f := k) x a]
  simp_rw [sub_mul, mul_comm (k _) _]
  rw [intervalIntegral.integral_sub (hk.continuousOn_mul (g := fun t => t) continuousOn_id) (hk.const_mul _),
    intervalIntegral.integral_const_mul]
  ring

private noncomputable def remTerm (a : ℝ) (k : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Ioo 0 a, max (t-x) 0 * k t

private lemma rem_eq {x : ℝ} (hx : x ∈ Ioo 0 a) :
    remTerm a k x = ∫ t in x..a, (t-x) * k t := by
  rw [remTerm, intervalIntegral.integral_of_le hx.2.le, ← restrict_Ioo_eq_restrict_Ioc]
  have h : Ioo 0 a ∩ Ioo x a = Ioo x a :=
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_left hx.1.le)
  calc
    _ = ∫ t in Ioo 0 a, (Ioo x a).indicator (fun s => (s-x)*k s) t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change max (t-x) 0 * k t = _
      by_cases hxt : x < t
      · rw [indicator_of_mem (show t ∈ Ioo x a from ⟨hxt,ht.2⟩), max_eq_left (by linarith)]
      · rw [indicator_of_notMem (show t ∉ Ioo x a from fun h' => hxt h'.1),
          max_eq_right (by linarith), zero_mul]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ioo, h]

private lemma rem_control (hk : IntegrableOn (fun t => t * k t) (Ioo 0 a)) :
    ContinuousOn (remTerm a k) (Icc 0 a) ∧
      ∀ x ∈ Icc 0 a, |remTerm a k x| ≤ ∫ t in Ioo 0 a, |t * k t| := by
  have hm : AEStronglyMeasurable k (volume.restrict (Ioo 0 a)) := by
    apply (hk.aestronglyMeasurable.mul
      (measurable_inv.aestronglyMeasurable (μ := volume.restrict (Ioo 0 a)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change t * k t * t⁻¹ = k t
    have := ht.1.ne'
    field_simp
  have hb (x : ℝ) (hx : x ∈ Icc 0 a) :
      ∀ᵐ t ∂volume.restrict (Ioo 0 a), ‖max (t-x) 0 * k t‖ ≤ |t * k t| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ hx.1) ht.1.le) (abs_nonneg _)
  constructor
  · exact continuousOn_of_dominated
      (fun x _ => (show Continuous (fun t : ℝ => max (t-x) 0) by fun_prop).aestronglyMeasurable.mul hm)
      hb hk.abs (.of_forall fun t => by fun_prop)
  · intro x hx
    rw [remTerm, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hk.abs (hb x hx)

private lemma slope_error (hk : IntegrableOn (fun t => t * k t) (Ioo 0 a))
    {y : ℝ} (hy : y ∈ Ioo 0 a) :
    |y * ∫ t in y..a, k t| ≤ ∫ t in Ioo 0 a, |t * k t| := by
  have hs := Ioo_subset_Ioo_left (b := a) hy.1.le
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hy.2.le,
    ← restrict_Ioo_eq_restrict_Ioc, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (hk.mono_set hs).abs ?_)
    (setIntegral_mono_set hk.abs (.of_forall fun t => abs_nonneg _) hs.eventuallyLE)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy.1, abs_of_pos (hy.1.trans ht.1)]
  exact mul_le_mul_of_nonneg_right ht.1.le (abs_nonneg _)

private lemma lp_control (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℝ → ℝ, MemLp w 2 μ →
      (∫ t, |w t| ∂μ) ≤ B * lpNorm w 2 μ := by
  let r : ℝ := 1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal
  have hr : 0 ≤ r := by norm_num [r]
  refine ⟨(μ univ ^ r).toReal + 1, by positivity, ?_⟩
  intro w hw
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hw.2.ne
      (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ univ)))
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hw.1)
  rw [ENNReal.toReal_mul, toReal_eLpNorm hw.1, toReal_eLpNorm hw.1,
    lpNorm_one_eq_integral_norm hw.1] at h
  simp only [Real.norm_eq_abs] at h
  exact h.trans (by nlinarith [show 0 ≤ lpNorm w 2 μ from lpNorm_nonneg])

/- Compare a value even at the singular endpoint with values on the right half.
The factor two absorbs |x-y| / y there. -/
private lemma comparison {x y u v R S M p q d : ℝ}
    (hx : x ∈ Icc 0 a) (hy : y ∈ Ioo (a/2) a)
    (hp : p = u + y*v + S) (hq : q = v - d)
    (hr : |R| ≤ M) (hs : |S| ≤ M) (hd : |y*d| ≤ M) :
    |u + x*v + R| - 4*M ≤ |p| + 2*|y*q| := by
  have hxy : |x-y| ≤ 2 * |y| := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,le_abs_self y]
  have hv : |y*v| ≤ |y*q| + M := by
    calc
      _ = |y*q + y*d| := by rw [hq]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hd)
  have ht : |(x-y)*v| ≤ 2 * (|y*q| + M) := by
    calc
      _ = |x-y| * |v| := abs_mul _ _
      _ ≤ 2 * |y| * |v| := mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
      _ = 2 * |y*v| := by rw [abs_mul, mul_assoc]
      _ ≤ _ := by linarith
  have he : u + x*v + R = p + (x-y)*v + (R-S) := by rw [hp]; ring
  rw [he]
  linarith [abs_add_le (p + (x-y)*v) (R-S), abs_add_le p ((x-y)*v), abs_sub R S]

private lemma average (ha : 0 < a) (hf : IntegrableOn f (Ioo 0 a))
    (hg : IntegrableOn g (Ioo 0 a)) {z : ℝ}
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (a/2) a), z ≤ |f y| + 2 * |g y|) :
    z ≤ (2/a) * ((∫ t in Ioo 0 a, |f t|) + 2 * ∫ t in Ioo 0 a, |g t|) := by
  have hs := Ioo_subset_Ioo_left (b := a) (show 0 ≤ a/2 by linarith)
  have hi : IntegrableOn (fun t => |f t| + 2 * |g t|) (Ioo 0 a) :=
    hf.abs.add (hg.abs.const_mul _)
  have h : (∫ _ in Ioo (a/2) a, z) ≤ ∫ t in Ioo 0 a, |f t| + 2 * |g t| :=
    (integral_mono_ae (integrable_const z) (hi.mono_set hs) hz).trans
      (setIntegral_mono_set hi (.of_forall fun t => by change (0 : ℝ) ≤ _; positivity)
        hs.eventuallyLE)
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul,
    integral_add hf.abs (hg.abs.const_mul _), integral_const_mul] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

private lemma combine {B X Y Z P Q M L : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hP : P ≤ B*X) (hQ : Q ≤ B*Y) (hM : M ≤ B*Z)
    (hL : L - 4*M ≤ 2/a * (P + 2*Q)) :
    L ≤ (4/a + 4) * B * (X + Y + Z) := by
  have h1 : P + 2*Q ≤ 2*B*(X+Y+Z) := by nlinarith
  have h2 : M ≤ B*(X+Y+Z) := by nlinarith
  have h3 := hL.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [show (4/a + 4) * B * (X+Y+Z) = 2/a * (2*B*(X+Y+Z)) + 4*(B*(X+Y+Z)) by ring]
  linarith

end WeightedInterval

open WeightedInterval

theorem OMA.solution : type_of% @OMA.S_mo_180292_c2.main := by
  intro a ha
  obtain ⟨B,hB,hLp⟩ := lp_control (volume.restrict (Ioo 0 a))
  refine ⟨(4/a + 4)*B, by positivity, ?_⟩
  rintro f g k ⟨hfg,hgk,hf,hg,hk⟩
  have hf' : IntegrableOn f (Ioo 0 a) := hf.integrable (by norm_num)
  have hg' : IntegrableOn (fun t => t*g t) (Ioo 0 a) := hg.integrable (by norm_num)
  have hk' : IntegrableOn (fun t => t*k t) (Ioo 0 a) := hk.integrable (by norm_num)
  obtain ⟨u,v,hv,hu⟩ := twice ha hfg hgk
  obtain ⟨hcont,hrem⟩ := rem_control hk'
  let F := fun x => u + x*v + remTerm a k x
  have hF : f =ᵐ[volume.restrict (Ioo 0 a)] F := by
    filter_upwards [hu,ae_restrict_mem measurableSet_Ioo] with x hx hxa
    unfold F
    rw [hx,rem_eq hxa]
  refine ⟨F, (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).add hcont, hF, ?_⟩
  intro x hx
  apply combine ha hB lpNorm_nonneg lpNorm_nonneg lpNorm_nonneg
    (hLp _ hf) (hLp _ hg) (hLp _ hk)
  apply average ha hf' hg'
  have hs := Ioo_subset_Ioo_left (b := a) (show 0 ≤ a/2 by linarith)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hF,
    ae_restrict_of_ae_restrict_of_subset hs hv, ae_restrict_mem measurableSet_Ioo] with y hy hvy hya
  have hy0 := hs hya
  exact comparison hx hya hy hvy (hrem x hx) (hrem y (Ioo_subset_Icc_self hy0))
    (slope_error hk' hy0)
