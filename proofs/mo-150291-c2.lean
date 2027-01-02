import OMAStatements.S_mo_150291_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-150291-c2.lean (declaration OMA.S_mo_150291_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Put w = -z > 0 and h(t) = 1/(√t √(1+wt)), whose antiderivative is (2/√w) arsinh(√(wt)).
-- For 0 < t < 1:  h(t) ≤ 1/√(t(1-t)(1+wt)) ≤ h(t) + (1/√w)(1 + 2/√(1-t))
-- (for t ≤ 1/2 use (1+t)²(1-t) ≥ 1 and t√w ≤ √(t(1+wt)); for t ≥ 1/2 use √w ≤ 2√(t(1+wt))).
-- Integrating, A/√w ≤ π gaussHalf(-w) ≤ (A + 5)/√w with A = 2 arsinh √w, and
-- log(4w) ≤ A ≤ log(4w + 4). With v = u/Λ², w = (v-1)/2 and √w Λ √(2/u) = √(1 - Λ²/u) → 1,
-- the quotient is squeezed between (A/log v)/√(1-Λ²/u) and ((A+5)/log v)/√(1-Λ²/u), both → 1.

namespace W60mo150291

open Real Set MeasureTheory Filter Topology

theorem pow_le_pow_left₀_iff_aux {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

noncomputable def hc (w t : ℝ) : ℝ := 1 / (√t * √(1 + w * t))

noncomputable def kc (t : ℝ) : ℝ := 1 / √(1 - t)

theorem ftc_h {w : ℝ} (hw : 0 < w) :
    IntegrableOn (hc w) (Ioo 0 1) ∧ ∫ t in Ioo (0:ℝ) 1, hc w t = 2 / √w * arsinh (√w) := by
  set F : ℝ → ℝ := fun t => 2 / √w * arsinh (√w * √t) with hF
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply Continuous.continuousOn
    exact continuous_const.mul (Real.continuous_arsinh.comp (continuous_const.mul
      Real.continuous_sqrt))
  have hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (hc w x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 := (((Real.hasDerivAt_sqrt hx0.ne').const_mul (√w)).arsinh).const_mul (2 / √w)
    have hsw : 0 < √w := Real.sqrt_pos.mpr hw
    have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
    have hs1 : 0 < √(1 + w * x) := Real.sqrt_pos.mpr (by positivity)
    refine h1.congr_deriv ?_
    rw [mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt hx0.le, smul_eq_mul, hc]
    field_simp
  have hnn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ hc w x := fun x _ => by unfold hc; positivity
  have hint : IntegrableOn (hc w) (Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hder hnn
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint)
  refine ⟨hint.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, heq]
  simp [hF]

theorem ftc_k : IntegrableOn kc (Ioo 0 1) ∧ ∫ t in Ioo (0:ℝ) 1, kc t = 2 := by
  set F : ℝ → ℝ := fun t => -2 * √(1 - t) with hF
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply Continuous.continuousOn
    exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
  have hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (kc x) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 := (((hasDerivAt_id' x).const_sub 1).sqrt hx1.ne').const_mul (-2)
    have hs : 0 < √(1 - x) := Real.sqrt_pos.mpr hx1
    refine h1.congr_deriv ?_
    unfold kc
    field_simp
  have hnn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ kc x := fun x _ => by unfold kc; positivity
  have hint : IntegrableOn kc (Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hder hnn
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint)
  refine ⟨hint.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, heq]
  simp [hF]

theorem alg_le {t w a b c r : ℝ} (ht0 : 0 < t) (hle : t ≤ 1/2) (hw : 0 < w) (ha : 0 < a)
    (hb : 0 < b) (hc' : 0 < c) (hr : 0 < r) (ha2 : a ^ 2 = t) (hb2 : b ^ 2 = 1 - t)
    (hc2 : c ^ 2 = 1 + w * t) (hr2 : r ^ 2 = w) :
    1 / (a * b * c) ≤ 1 / (a * c) + 1 / r * (1 + 2 * (1 / b)) := by
  have habc : 0 < a * b * c := by positivity
  have hac : 0 < a * c := by positivity
  have hx : 1 ≤ (1 + t) * b := by
    have h3 : ((1 + t) * b) ^ 2 = (1 + t) ^ 2 * (1 - t) := by rw [mul_pow, hb2]
    have h4' : 0 < 1 - t - t ^ 2 := by nlinarith
    have h4 : 1 ≤ (1 + t) ^ 2 * (1 - t) := by
      rw [show (1 + t) ^ 2 * (1 - t) = 1 + t * (1 - t - t ^ 2) by ring]
      nlinarith [mul_pos ht0 h4']
    have h5 : 0 ≤ (1 + t) * b := by positivity
    nlinarith
  have hy : t * r ≤ a * c := by
    have h5 : (t * r) ^ 2 = t ^ 2 * w := by rw [mul_pow, hr2]
    have h6 : (a * c) ^ 2 = t * (1 + w * t) := by rw [mul_pow, ha2, hc2]
    have h7 : (t * r) ^ 2 ≤ (a * c) ^ 2 := by rw [h5, h6]; nlinarith
    exact pow_le_pow_left₀_iff_aux h7 hac.le
  have e1 : 1 / (a * b * c) ≤ 1 / (a * c) + t / (a * c) := by
    rw [← add_div, div_le_div_iff₀ habc hac]
    have := mul_le_mul_of_nonneg_left hx hac.le
    linarith
  have e2 : t / (a * c) ≤ 1 / r := by
    rw [div_le_div_iff₀ hac hr]; linarith
  have e3 : 1 / r ≤ 1 / r * (1 + 2 * (1 / b)) := by
    apply le_mul_of_one_le_right (by positivity)
    have : 0 ≤ 1 / b := by positivity
    linarith
  linarith

theorem alg_gt {t w a b c r : ℝ} (hgt : 1/2 < t) (hw : 0 < w) (ha : 0 < a)
    (hb : 0 < b) (hc' : 0 < c) (hr : 0 < r) (ha2 : a ^ 2 = t)
    (hc2 : c ^ 2 = 1 + w * t) (hr2 : r ^ 2 = w) :
    1 / (a * b * c) ≤ 1 / (a * c) + 1 / r * (1 + 2 * (1 / b)) := by
  have habc : 0 < a * b * c := by positivity
  have hy : r ≤ 2 * (a * c) := by
    have h6 : (2 * (a * c)) ^ 2 = 4 * (t * (1 + w * t)) := by
      rw [mul_pow, mul_pow, ha2, hc2]; ring
    have h7 : r ^ 2 ≤ (2 * (a * c)) ^ 2 := by
      rw [h6, hr2]; nlinarith [mul_pos hw (by linarith : (0:ℝ) < t)]
    exact pow_le_pow_left₀_iff_aux h7 (by positivity)
  have e1 : 1 / (a * b * c) ≤ 1 / r * (2 * (1 / b)) := by
    rw [show 1 / r * (2 * (1 / b)) = 2 / (r * b) by field_simp, div_le_div_iff₀ habc
      (by positivity)]
    have := mul_le_mul_of_nonneg_right hy hb.le
    linarith
  have e2 : 1 / r * (2 * (1 / b)) ≤ 1 / r * (1 + 2 * (1 / b)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : 0 ≤ 1 / (a * c) := by positivity
  linarith

/-- The pointwise comparison of the Euler integrand with `h` (both sides). -/
theorem pointwise {w t : ℝ} (hw : 0 < w) (ht : t ∈ Ioo (0:ℝ) 1) :
    hc w t ≤ 1 / √(t * (1 - t) * (1 + w * t)) ∧
      1 / √(t * (1 - t) * (1 + w * t)) ≤ hc w t + 1 / √w * (1 + 2 * kc t) := by
  obtain ⟨ht0, ht1⟩ := ht
  have h1t : 0 < 1 - t := by linarith
  have hwt : 0 < 1 + w * t := by positivity
  have ha : 0 < √t := Real.sqrt_pos.mpr ht0
  have hb : 0 < √(1 - t) := Real.sqrt_pos.mpr h1t
  have hc' : 0 < √(1 + w * t) := Real.sqrt_pos.mpr hwt
  have hr : 0 < √w := Real.sqrt_pos.mpr hw
  have hs : √(t * (1 - t) * (1 + w * t)) = √t * √(1 - t) * √(1 + w * t) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ht0.le]
  rw [hs]
  have hhc : hc w t = 1 / (√t * √(1 + w * t)) := rfl
  have hkc : kc t = 1 / √(1 - t) := rfl
  rw [hhc, hkc]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    have hb1 : √(1 - t) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have := mul_le_mul_of_nonneg_left hb1 (mul_pos ha hc').le
    nlinarith
  · rcases le_or_gt t (1/2) with hle | hgt
    · exact alg_le ht0 hle hw ha hb hc' hr (Real.sq_sqrt ht0.le) (Real.sq_sqrt h1t.le)
        (Real.sq_sqrt hwt.le) (Real.sq_sqrt hw.le)
    · exact alg_gt hgt hw ha hb hc' hr (Real.sq_sqrt ht0.le) (Real.sq_sqrt hwt.le)
        (Real.sq_sqrt hw.le)

theorem bounds {w : ℝ} (hw : 0 < w) :
    (2 / √w * arsinh √w) / π ≤ OMA.S_mo_150291_c2.gaussHalf (-w) ∧
      OMA.S_mo_150291_c2.gaussHalf (-w) ≤ (2 / √w * arsinh √w + 5 / √w) / π := by
  obtain ⟨hhi, hhv⟩ := ftc_h hw
  obtain ⟨hki, hkv⟩ := ftc_k
  have hpi : 0 < π := Real.pi_pos
  set f : ℝ → ℝ := fun t => 1 / (π * √(t * (1 - t) * (1 - (-w) * t))) with hf
  have hfeq : ∀ t, f t = 1 / π * (1 / √(t * (1 - t) * (1 + w * t))) := by
    intro t; rw [hf, one_div_mul_one_div]; ring_nf
  have hup_int : IntegrableOn (fun t => 1 / π * (hc w t + 1 / √w * (1 + 2 * kc t))) (Ioo 0 1) :=
    (hhi.add ((integrableOn_const (by simp) (by simp)).add
      (hki.const_mul 2) |>.const_mul (1 / √w))).const_mul (1 / π)
  have hlo_int : IntegrableOn (fun t => 1 / π * hc w t) (Ioo 0 1) := hhi.const_mul (1 / π)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) := by
    apply Measurable.aestronglyMeasurable
    rw [hf]; fun_prop
  have hf_int : IntegrableOn f (Ioo 0 1) := by
    refine Integrable.mono' hup_int hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hf]; positivity), hfeq]
    exact mul_le_mul_of_nonneg_left (pointwise hw ht).2 (by positivity)
  have hG : OMA.S_mo_150291_c2.gaussHalf (-w) = ∫ t in Ioo (0:ℝ) 1, f t := rfl
  constructor
  · have := setIntegral_mono_on hlo_int hf_int measurableSet_Ioo (fun t ht => by
      rw [hfeq]; exact mul_le_mul_of_nonneg_left (pointwise hw ht).1 (by positivity))
    rw [integral_const_mul, hhv] at this
    rw [hG]; calc (2 / √w * arsinh √w) / π = 1 / π * (2 / √w * arsinh √w) := by ring
      _ ≤ _ := this
  · have i1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 1) :=
      integrableOn_const (by simp) (by simp)
    have i2 : IntegrableOn (fun t => 2 * kc t) (Ioo 0 1) := hki.const_mul 2
    have i3 : IntegrableOn (fun t => 1 + 2 * kc t) (Ioo 0 1) := i1.add i2
    have i4 : IntegrableOn (fun t => 1 / √w * (1 + 2 * kc t)) (Ioo 0 1) := i3.const_mul _
    have hI : ∫ t in Ioo (0:ℝ) 1, (hc w t + 1 / √w * (1 + 2 * kc t)) =
        2 / √w * arsinh √w + 5 / √w := by
      rw [integral_add hhi i4, integral_const_mul, integral_add i1 i2, integral_const_mul, hhv,
        hkv, setIntegral_const]
      simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
      ring
    have := setIntegral_mono_on hf_int hup_int measurableSet_Ioo (fun t ht => by
      rw [hfeq]; exact mul_le_mul_of_nonneg_left (pointwise hw ht).2 (by positivity))
    rw [integral_const_mul, hI] at this
    rw [hG]; refine this.trans (le_of_eq ?_)
    ring

/-- `2 arsinh √((v-1)/2) / log v → 1`. -/
theorem tendsto_A : Tendsto (fun v : ℝ => 2 * arsinh √((v - 1) / 2) / Real.log v) atTop (𝓝 1) := by
  have hlog := Real.tendsto_log_atTop
  have hp : Tendsto (fun v : ℝ => 1 + Real.log (2 + 2 / v) / Real.log v) atTop (𝓝 1) := by
    have h1 : Tendsto (fun v : ℝ => Real.log (2 + 2 / v)) atTop (𝓝 (Real.log 2)) := by
      have h2 : Tendsto (fun v : ℝ => 2 + 2 / v) atTop (𝓝 2) := by
        have hc2 : Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
        simpa using hc2.add (hc2.div_atTop tendsto_id)
      exact ((Real.continuousAt_log (by norm_num)).tendsto).comp h2
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).add (h1.div_atTop hlog)
  have hm : Tendsto (fun v : ℝ => 1 + Real.log (2 - 2 / v) / Real.log v) atTop (𝓝 1) := by
    have h1 : Tendsto (fun v : ℝ => Real.log (2 - 2 / v)) atTop (𝓝 (Real.log 2)) := by
      have h2 : Tendsto (fun v : ℝ => 2 - 2 / v) atTop (𝓝 2) := by
        have hc2 : Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
        simpa using hc2.sub (hc2.div_atTop tendsto_id)
      exact ((Real.continuousAt_log (by norm_num)).tendsto).comp h2
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).add (h1.div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with v hv
    have hv0 : 0 < v := by linarith
    have hlv : 0 < Real.log v := Real.log_pos hv
    have hw : 0 < (v - 1) / 2 := by linarith
    have e : 1 + Real.log (2 - 2 / v) / Real.log v = Real.log (2 * v - 2) / Real.log v := by
      have h2 : 0 < 2 - 2 / v := by
        rw [sub_pos, div_lt_iff₀ hv0]; linarith
      rw [show 2 * v - 2 = v * (2 - 2 / v) by field_simp, Real.log_mul hv0.ne' h2.ne']
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hlv.le
    -- log (2v - 2) ≤ 2 arsinh √w
    set w := (v - 1) / 2 with hw_def
    have hsw : 0 < √w := Real.sqrt_pos.mpr hw
    have hsq : √w ^ 2 = w := Real.sq_sqrt hw.le
    have h1w : 0 ≤ 1 + √w ^ 2 := by positivity
    have hs1 : √w ≤ √(1 + √w ^ 2) := by
      rw [show √w = √(√w ^ 2) from (Real.sqrt_sq hsw.le).symm]
      exact Real.sqrt_le_sqrt (by rw [Real.sqrt_sq hsw.le]; linarith)
    have hs2 : √(1 + √w ^ 2) ^ 2 = 1 + √w ^ 2 := Real.sq_sqrt h1w
    rw [Real.arsinh, ← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (by positivity : (0:ℝ) ≤ √(1 + √w ^ 2) + 3 * √w)]
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with v hv
    have hv0 : 0 < v := by linarith
    have hlv : 0 < Real.log v := Real.log_pos hv
    have hw : 0 < (v - 1) / 2 := by linarith
    have e : 1 + Real.log (2 + 2 / v) / Real.log v = Real.log (2 * v + 2) / Real.log v := by
      have h2 : 0 < 2 + 2 / v := by positivity
      rw [show 2 * v + 2 = v * (2 + 2 / v) by field_simp, Real.log_mul hv0.ne' h2.ne']
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hlv.le
    set w := (v - 1) / 2 with hw_def
    have hsw : 0 < √w := Real.sqrt_pos.mpr hw
    have hsq : √w ^ 2 = w := Real.sq_sqrt hw.le
    have h1w : 0 ≤ 1 + √w ^ 2 := by positivity
    have hs1 : √w ≤ √(1 + √w ^ 2) := by
      rw [show √w = √(√w ^ 2) from (Real.sqrt_sq hsw.le).symm]
      exact Real.sqrt_le_sqrt (by rw [Real.sqrt_sq hsw.le]; linarith)
    have hs2 : √(1 + √w ^ 2) ^ 2 = 1 + √w ^ 2 := Real.sq_sqrt h1w
    rw [Real.arsinh, ← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (by positivity : (0:ℝ) ≤ 3 * √(1 + √w ^ 2) + √w)]

end W60mo150291

open Real Set MeasureTheory Filter Topology W60mo150291 in
theorem OMA.solution : type_of% @OMA.S_mo_150291_c2.main := by
  intro Λ hΛ
  have hv : Tendsto (fun u : ℝ => u / Λ ^ 2) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  -- the three pieces
  have T1 : Tendsto (fun u : ℝ => 2 * arsinh √((u / Λ ^ 2 - 1) / 2) / Real.log (u / Λ ^ 2))
      atTop (𝓝 1) := tendsto_A.comp hv
  have T2 : Tendsto (fun u : ℝ => 5 / Real.log (u / Λ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hv)
  have T3 : Tendsto (fun u : ℝ => √((u / Λ ^ 2 - 1) / 2) * Λ * √(2 / u)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ => √(1 - Λ ^ 2 / u)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ => 1 - Λ ^ 2 / u) atTop (𝓝 1) := by
        have hc1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have hc2 : Tendsto (fun _ : ℝ => Λ ^ 2) atTop (𝓝 (Λ ^ 2)) := tendsto_const_nhds
        simpa using hc1.sub (hc2.div_atTop tendsto_id)
      have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Real.sqrt_one] at h2
      exact h2
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (Λ ^ 2)] with u hu
    have hu0 : 0 < u := lt_trans (by positivity) hu
    have hw0 : 0 ≤ (u / Λ ^ 2 - 1) / 2 := by
      rw [le_div_iff₀ (by norm_num), zero_mul, sub_nonneg, le_div_iff₀ (by positivity)]
      linarith
    calc √(1 - Λ ^ 2 / u) = √((u / Λ ^ 2 - 1) / 2 * Λ ^ 2 * (2 / u)) := by
          congr 1; field_simp
      _ = √((u / Λ ^ 2 - 1) / 2) * √(Λ ^ 2) * √(2 / u) := by
          rw [Real.sqrt_mul (mul_nonneg hw0 (sq_nonneg Λ)), Real.sqrt_mul hw0]
      _ = _ := by rw [Real.sqrt_sq hΛ.le]
  have hL : Tendsto (fun u : ℝ => (2 * arsinh √((u / Λ ^ 2 - 1) / 2) / Real.log (u / Λ ^ 2)) /
      (√((u / Λ ^ 2 - 1) / 2) * Λ * √(2 / u))) atTop (𝓝 1) := by
    have := T1.div T3 one_ne_zero
    rw [div_one] at this
    exact this
  have hU : Tendsto (fun u : ℝ => (2 * arsinh √((u / Λ ^ 2 - 1) / 2) / Real.log (u / Λ ^ 2) +
      5 / Real.log (u / Λ ^ 2)) / (√((u / Λ ^ 2 - 1) / 2) * Λ * √(2 / u))) atTop (𝓝 1) := by
    have := (T1.add T2).div T3 one_ne_zero
    rw [add_zero, div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_gt_atTop (Λ ^ 2)] with u hu
    have hu0 : 0 < u := lt_trans (by positivity) hu
    have hv1 : 1 < u / Λ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
    have hw : 0 < (u / Λ ^ 2 - 1) / 2 := by linarith
    have hlv : 0 < Real.log (u / Λ ^ 2) := Real.log_pos hv1
    have hsw : 0 < √((u / Λ ^ 2 - 1) / 2) := Real.sqrt_pos.mpr hw
    have hs2 : 0 < √(2 / u) := Real.sqrt_pos.mpr (by positivity)
    have hD : 0 < Λ / π * √(2 / u) * Real.log (u / Λ ^ 2) := by
      have := Real.pi_pos; positivity
    have hz : (1 - u / Λ ^ 2) / 2 = -((u / Λ ^ 2 - 1) / 2) := by ring
    rw [hz]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (bounds hw).1 hD.le)
    have := Real.pi_pos
    field_simp
  · filter_upwards [eventually_gt_atTop (Λ ^ 2)] with u hu
    have hu0 : 0 < u := lt_trans (by positivity) hu
    have hv1 : 1 < u / Λ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
    have hw : 0 < (u / Λ ^ 2 - 1) / 2 := by linarith
    have hlv : 0 < Real.log (u / Λ ^ 2) := Real.log_pos hv1
    have hsw : 0 < √((u / Λ ^ 2 - 1) / 2) := Real.sqrt_pos.mpr hw
    have hs2 : 0 < √(2 / u) := Real.sqrt_pos.mpr (by positivity)
    have hD : 0 < Λ / π * √(2 / u) * Real.log (u / Λ ^ 2) := by
      have := Real.pi_pos; positivity
    have hz : (1 - u / Λ ^ 2) / 2 = -((u / Λ ^ 2 - 1) / 2) := by ring
    rw [hz]
    refine le_trans (div_le_div_of_nonneg_right (bounds hw).2 hD.le) (le_of_eq ?_)
    have := Real.pi_pos
    field_simp
