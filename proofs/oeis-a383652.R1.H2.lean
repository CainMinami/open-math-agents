import OMAReductions.R_oeis_a383652_R1
import Mathlib

namespace Oeisa383652H2

open Filter Finset MeasureTheory intervalIntegral
open scoped Topology

/-! ### Part 1: Integrand and convergence of lower Riemann sums -/

private noncomputable def f (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp (-x) * Real.exp (-1 / x)

private lemma f_nonneg (x : ℝ) : 0 ≤ f x := by
  unfold f
  split_ifs <;> positivity

private lemma f_le_exp_neg (x : ℝ) : f x ≤ Real.exp (-x) := by
  unfold f
  split_ifs with hx
  · positivity
  · have hpos : 0 < x := lt_of_not_ge hx
    have h1 : Real.exp (-1 / x) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le)
    calc
      Real.exp (-x) * Real.exp (-1 / x) ≤ Real.exp (-x) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-x) := mul_one _

private lemma f_le_abs (x : ℝ) : f x ≤ |x| := by
  unfold f
  split_ifs with hx
  · exact abs_nonneg x
  · have hpos : 0 < x := lt_of_not_ge hx
    have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hinv : 1 / x ≤ Real.exp (1 / x) := by linarith [Real.add_one_le_exp (1 / x)]
    have heinv : Real.exp (-1 / x) ≤ x := by
      rw [show (-1 : ℝ) / x = -(1 / x) by ring, Real.exp_neg]
      calc
        (Real.exp (1 / x))⁻¹ ≤ (1 / x)⁻¹ :=
          inv_anti₀ (by positivity) hinv
        _ = x := by rw [one_div, inv_inv]
    calc
      Real.exp (-x) * Real.exp (-1 / x) ≤ 1 * x :=
        mul_le_mul hex heinv (Real.exp_pos _).le zero_le_one
      _ = |x| := by rw [one_mul, abs_of_pos hpos]

private lemma f_continuous : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [f, (Set.mem_Iio.1 hy).le]
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, show f 0 = 0 by simp [f]]
    exact squeeze_zero f_nonneg f_le_abs (by simpa using continuous_abs.tendsto (0 : ℝ))
  · have hev : f =ᶠ[𝓝 x] fun y => Real.exp (-y) * Real.exp (-1 / y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [f, not_le.2 (Set.mem_Ioi.1 hy)]
    have hcont : ContinuousAt (fun y : ℝ => Real.exp (-y) * Real.exp (-1 / y)) x := by
      refine (Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt).mul ?_
      refine Real.continuous_exp.continuousAt.comp ?_
      exact continuousAt_const.div continuousAt_id hx.ne'
    exact hcont.congr hev.symm

private lemma f_integrableOn_Ioi : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hexp' : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    simpa only [neg_one_mul] using hexp
  refine hexp'.mono' f_continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (f_nonneg x)]
  exact f_le_exp_neg x

private noncomputable def I : ℝ := ∫ x in Set.Ioi (0 : ℝ), f x

private lemma tendsto_integral_f_I :
    Tendsto (fun m : ℕ => ∫ x in (0 : ℝ)..(m : ℝ), f x) atTop (𝓝 I) := by
  have h := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) (f := f)
    f_integrableOn_Ioi tendsto_id
  exact h.comp tendsto_natCast_atTop_atTop

private lemma integral_exp_neg (a b : ℝ) :
    ∫ x in a..b, Real.exp (-x) = Real.exp (-a) - Real.exp (-b) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := hasDerivAt_neg x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * (-1))) x := h2.neg
    convert h3 using 1
    ring
  have hcont : IntervalIntegrable (fun x : ℝ => Real.exp (-x)) volume a b :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  ring

private lemma tendsto_riemann_sum :
    Tendsto (fun m : ℕ => ∑ k ∈ range (m * m),
      (Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m)) *
        (1 - Real.exp (-(m : ℝ) / ((k : ℝ) + 1)))) atTop (𝓝 (1 - I)) := by
  let w := fun (m k : ℕ) => Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m)
  let v := fun (m k : ℕ) => if k = 0 then 0 else Real.exp (-(m : ℝ) / k)
  let S := fun m : ℕ => ∑ k ∈ range (m * m), w m k * Real.exp (-(m : ℝ) / ((k : ℝ) + 1))
  have hS_tendsto : Tendsto S atTop (𝓝 I) := by
    have hlo : ∀ᶠ m : ℕ in atTop, ∫ x in (0 : ℝ)..(m : ℝ), f x ≤ S m := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hpart : ∫ x in (0 : ℝ)..(m : ℝ), f x =
          ∑ k ∈ range (m * m), ∫ x in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), f x := by
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
          (a := fun k : ℕ => (k : ℝ) / m) (n := m * m)
          (fun k _ => f_continuous.intervalIntegrable _ _)
        rw [Nat.cast_zero, zero_div, Nat.cast_mul, mul_div_cancel_right₀ _ hm'.ne'] at hadj
        simpa only [Nat.cast_add, Nat.cast_one] using hadj.symm
      rw [hpart]
      apply Finset.sum_le_sum
      intro k _
      have hab : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
      have hint_r : IntervalIntegrable
          (fun x : ℝ => Real.exp (-x) * Real.exp (-(m : ℝ) / ((k : ℝ) + 1))) volume
          ((k : ℝ) / m) (((k : ℝ) + 1) / m) :=
        ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable _ _
      calc
        ∫ x in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), f x
            ≤ ∫ x in ((k : ℝ) / m)..(((k : ℝ) + 1) / m),
                Real.exp (-x) * Real.exp (-(m : ℝ) / ((k : ℝ) + 1)) := by
              apply intervalIntegral.integral_mono_on hab (f_continuous.intervalIntegrable _ _) hint_r
              intro x hx
              unfold f
              split_ifs with hx0
              · positivity
              · have hxpos : 0 < x := lt_of_not_ge hx0
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                rw [Real.exp_le_exp]
                have h1 : (m : ℝ) / ((k : ℝ) + 1) ≤ 1 / x := by
                  rw [div_le_div_iff₀ (by positivity) hxpos, one_mul]
                  have h2 := hx.2
                  rw [le_div_iff₀ hm'] at h2
                  linarith
                rw [neg_div, neg_div]
                linarith
        _ = (∫ x in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), Real.exp (-x)) *
              Real.exp (-(m : ℝ) / ((k : ℝ) + 1)) :=
              intervalIntegral.integral_mul_const _ _
        _ = w m k * Real.exp (-(m : ℝ) / ((k : ℝ) + 1)) := by
              rw [integral_exp_neg]
              simp only [w, neg_div]
    have hhi : ∀ᶠ m : ℕ in atTop, S m ≤ (∫ x in (0 : ℝ)..(m : ℝ), f x) + 1 / (m : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hpart : ∫ x in (0 : ℝ)..(m : ℝ), f x =
          ∑ k ∈ range (m * m), ∫ x in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), f x := by
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
          (a := fun k : ℕ => (k : ℝ) / m) (n := m * m)
          (fun k _ => f_continuous.intervalIntegrable _ _)
        rw [Nat.cast_zero, zero_div, Nat.cast_mul, mul_div_cancel_right₀ _ hm'.ne'] at hadj
        simpa only [Nat.cast_add, Nat.cast_one] using hadj.symm
      have hlow_int : ∑ k ∈ range (m * m), w m k * v m k ≤ ∫ x in (0 : ℝ)..(m : ℝ), f x := by
        rw [hpart]
        apply Finset.sum_le_sum
        intro k _
        have hab : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
        by_cases hk : k = 0
        · subst hk
          simp only [v, if_pos rfl, mul_zero]
          exact intervalIntegral.integral_nonneg hab (fun x _ => f_nonneg x)
        · have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hint_l : IntervalIntegrable
              (fun x : ℝ => Real.exp (-x) * v m k) volume
              ((k : ℝ) / m) (((k : ℝ) + 1) / m) :=
            ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable _ _
          have hstep : w m k * v m k =
              ∫ x in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), Real.exp (-x) * v m k := by
            rw [intervalIntegral.integral_mul_const, integral_exp_neg]
            simp only [w, neg_div]
          rw [hstep]
          apply intervalIntegral.integral_mono_on hab hint_l (f_continuous.intervalIntegrable _ _)
          intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le (div_pos hk' hm') hx.1
          simp only [f, if_neg (not_le.2 hxpos), v, if_neg hk]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [Real.exp_le_exp]
          have h1 : 1 / x ≤ (m : ℝ) / k := by
            rw [div_le_div_iff₀ hxpos hk', one_mul]
            have h2 := hx.1
            rw [div_le_iff₀ hm'] at h2
            linarith
          rw [neg_div, neg_div]
          linarith
      have hw : ∀ k : ℕ, w m k ≤ 1 / (m : ℝ) := by
        intro k
        simp only [w]
        rw [show -((k : ℝ) + 1) / m = -(k : ℝ) / m + -(1 / (m : ℝ)) by ring,
          Real.exp_add, ← mul_one_sub]
        have he : Real.exp (-(k : ℝ) / m) ≤ 1 :=
          Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hm'.le)
        have h0 : 0 ≤ 1 - Real.exp (-(1 / (m : ℝ))) :=
          sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
        have h1 := Real.add_one_le_exp (-(1 / (m : ℝ)))
        calc
          Real.exp (-(k : ℝ) / m) * (1 - Real.exp (-(1 / (m : ℝ))))
              ≤ 1 * (1 - Real.exp (-(1 / (m : ℝ)))) := mul_le_mul_of_nonneg_right he h0
          _ ≤ 1 / (m : ℝ) := by linarith
      have hv_mono : ∀ k : ℕ, v m k ≤ v m (k + 1) := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp only [v, if_pos rfl, Nat.succ_ne_zero, if_false]; positivity
        · simp only [v, if_neg hk, Nat.succ_ne_zero, if_false, Real.exp_le_exp, neg_div,
            neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hm'.le
            (by exact_mod_cast Nat.pos_of_ne_zero hk) (by norm_cast; omega)
      have hvar : ∑ k ∈ range (m * m), (v m (k + 1) - v m k) ≤ 1 := by
        rw [Finset.sum_range_sub]
        simp only [v, if_pos rfl, sub_zero]
        split_ifs
        · norm_num
        · exact Real.exp_le_one_iff.2
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hm'.le) (Nat.cast_nonneg _))
      have hdiff : S m - ∑ k ∈ range (m * m), w m k * v m k ≤ 1 / (m : ℝ) := by
        have hrew : S m - ∑ k ∈ range (m * m), w m k * v m k =
            ∑ k ∈ range (m * m), w m k * (v m (k + 1) - v m k) := by
          simp only [S, ← Finset.sum_sub_distrib, ← mul_sub, v, Nat.succ_ne_zero, if_false,
            Nat.cast_add, Nat.cast_one]
        rw [hrew]
        calc
          ∑ k ∈ range (m * m), w m k * (v m (k + 1) - v m k)
              ≤ ∑ k ∈ range (m * m), (1 / (m : ℝ)) * (v m (k + 1) - v m k) :=
                Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.2 (hv_mono k))
          _ = (1 / (m : ℝ)) * ∑ k ∈ range (m * m), (v m (k + 1) - v m k) := by
                rw [← Finset.mul_sum]
          _ ≤ (1 / (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left hvar (by positivity)
          _ = 1 / (m : ℝ) := mul_one _
      linarith
    have hhi_lim : Tendsto (fun m : ℕ => (∫ x in (0 : ℝ)..(m : ℝ), f x) + 1 / (m : ℝ))
        atTop (𝓝 I) := by
      simpa only [add_zero] using tendsto_integral_f_I.add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_integral_f_I hhi_lim hlo hhi
  have hW_tendsto : Tendsto (fun m : ℕ => 1 - Real.exp (-(m : ℝ))) atTop (𝓝 1) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub h
  have hsub := hW_tendsto.sub hS_tendsto
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hwsum : ∑ k ∈ range (m * m), w m k = 1 - Real.exp (-(m : ℝ)) := by
    simp only [w]
    have h1 : ∀ k : ℕ, Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m) =
        Real.exp (-((k : ℝ) / m)) - Real.exp (-(((k + 1 : ℕ) : ℝ) / m)) := by
      intro k; simp only [Nat.cast_add, Nat.cast_one, neg_div]
    simp_rw [h1]
    rw [Finset.sum_range_sub' (fun k : ℕ => Real.exp (-((k : ℝ) / m))) (m * m)]
    simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, Nat.cast_mul]
    rw [mul_div_cancel_right₀ _ hm'.ne']
  rw [← hwsum]
  simp only [S, ← Finset.sum_sub_distrib, ← mul_one_sub]
  rfl

/-! ### Part 2: Reduction of I to the integral of g on [0, 3] and tail bound -/

private noncomputable def g (t : ℝ) : ℝ :=
  2 * Real.cosh t * Real.exp (-2 * Real.cosh t)

private lemma g_eq_exp (t : ℝ) :
    g t = (Real.exp t + Real.exp (-t)) * Real.exp (-(Real.exp t + Real.exp (-t))) := by
  have hc : 2 * Real.cosh t = Real.exp t + Real.exp (-t) := by rw [Real.cosh_eq]; ring
  unfold g
  rw [show -2 * Real.cosh t = -(2 * Real.cosh t) by ring, hc]

private lemma g_continuous : Continuous g := by
  unfold g
  exact (continuous_const.mul Real.continuous_cosh).mul
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))

private lemma integral_f_eq_integral_g :
    ∫ x in (Real.exp (-3))..(Real.exp 3), f x = ∫ t in (0 : ℝ)..3, g t := by
  have hcomp : ∫ t in (-3 : ℝ)..3, f (Real.exp t) * Real.exp t =
      ∫ x in (Real.exp (-3))..(Real.exp 3), f x := by
    exact intervalIntegral.integral_comp_mul_deriv
      (fun t _ => Real.hasDerivAt_exp t)
      Real.continuous_exp.continuousOn
      f_continuous
  rw [← hcomp]
  have hfun : ∀ t : ℝ, f (Real.exp t) * Real.exp t =
      Real.exp (-2 * Real.cosh t) * Real.exp t := by
    intro t
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hc : 2 * Real.cosh t = Real.exp t + Real.exp (-t) := by rw [Real.cosh_eq]; ring
    simp only [f, if_neg (not_le.2 hpos)]
    rw [← Real.exp_add]
    congr 2
    rw [show (-1 : ℝ) / Real.exp t = -Real.exp (-t) by rw [Real.exp_neg]; ring]
    linarith
  simp_rw [hfun]
  have hcont : Continuous (fun t : ℝ => Real.exp (-2 * Real.cosh t) * Real.exp t) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul Real.continuous_exp
  have hcont' : Continuous (fun t : ℝ => Real.exp (-2 * Real.cosh t) * Real.exp (-t)) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_exp.comp continuous_neg)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-3) 0) (hcont.intervalIntegrable 0 3)]
  have hneg : ∫ t in (-3 : ℝ)..0, Real.exp (-2 * Real.cosh t) * Real.exp t =
      ∫ t in (0 : ℝ)..3, Real.exp (-2 * Real.cosh t) * Real.exp (-t) := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun t : ℝ => Real.exp (-2 * Real.cosh t) * Real.exp t) (a := (0 : ℝ)) (b := 3)
    simpa only [neg_zero, Real.cosh_neg] using h1.symm
  rw [hneg, ← intervalIntegral.integral_add (hcont'.intervalIntegrable 0 3) (hcont.intervalIntegrable 0 3)]
  congr 1
  ext t
  have hc : 2 * Real.cosh t = Real.exp t + Real.exp (-t) := by rw [Real.cosh_eq]; ring
  unfold g
  rw [hc]
  ring

private lemma integral_g_le_I : ∫ t in (0 : ℝ)..3, g t ≤ I := by
  have hev : ∀ᶠ m : ℕ in atTop, ∫ t in (0 : ℝ)..3, g t ≤ ∫ x in (0 : ℝ)..(m : ℝ), f x := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 3))] with m hm
    have hm3 : Real.exp 3 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have hsplit1 : ∫ x in (0 : ℝ)..(m : ℝ), f x =
        (∫ x in (0 : ℝ)..(Real.exp (-3)), f x) + (∫ x in (Real.exp (-3))..(m : ℝ), f x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (f_continuous.intervalIntegrable _ _) (f_continuous.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ x in (Real.exp (-3))..(m : ℝ), f x =
        (∫ x in (Real.exp (-3))..(Real.exp 3), f x) + (∫ x in (Real.exp 3)..(m : ℝ), f x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (f_continuous.intervalIntegrable _ _) (f_continuous.intervalIntegrable _ _)).symm
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..(Real.exp (-3)), f x :=
      intervalIntegral.integral_nonneg (Real.exp_pos _).le (fun x _ => f_nonneg x)
    have h2 : 0 ≤ ∫ x in (Real.exp 3)..(m : ℝ), f x :=
      intervalIntegral.integral_nonneg hm3 (fun x _ => f_nonneg x)
    rw [hsplit1, hsplit2, integral_f_eq_integral_g]
    linarith
  exact ge_of_tendsto tendsto_integral_f_I hev

private lemma I_le_integral_g_add_tail : I ≤ (∫ t in (0 : ℝ)..3, g t) + 1 / 10 ^ 8 := by
  have htail_val : 2 * Real.exp (-Real.exp 3) ≤ 1 / (10 : ℝ) ^ 8 := by
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (20 : ℝ) ≤ Real.exp 3 := by
      have h : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h]
      nlinarith
    have he20 : (2 * 10 ^ 8 : ℝ) ≤ Real.exp 20 := by
      have h1 : (2.718 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he1 20
      have h2 : (Real.exp 1) ^ 20 = Real.exp 20 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2 * 10 ^ 8 : ℝ) ≤ (2.718 : ℝ) ^ 20 := by norm_num
      linarith
    have hmono : Real.exp (-Real.exp 3) ≤ Real.exp (-20) := Real.exp_le_exp.2 (by linarith)
    have hinv : Real.exp (-20) ≤ (2 * 10 ^ 8 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) he20
    have hcomb : Real.exp (-Real.exp 3) ≤ (2 * 10 ^ 8 : ℝ)⁻¹ := hmono.trans hinv
    linarith [show 2 * (2 * (10 : ℝ) ^ 8)⁻¹ = 1 / (10 : ℝ) ^ 8 by norm_num]
  have hev : ∀ᶠ m : ℕ in atTop,
      ∫ x in (0 : ℝ)..(m : ℝ), f x ≤ (∫ t in (0 : ℝ)..3, g t) + 2 * Real.exp (-Real.exp 3) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 3))] with m hm
    have hm3 : Real.exp 3 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have hsplit1 : ∫ x in (0 : ℝ)..(m : ℝ), f x =
        (∫ x in (0 : ℝ)..(Real.exp (-3)), f x) + (∫ x in (Real.exp (-3))..(m : ℝ), f x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (f_continuous.intervalIntegrable _ _) (f_continuous.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ x in (Real.exp (-3))..(m : ℝ), f x =
        (∫ x in (Real.exp (-3))..(Real.exp 3), f x) + (∫ x in (Real.exp 3)..(m : ℝ), f x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (f_continuous.intervalIntegrable _ _) (f_continuous.intervalIntegrable _ _)).symm
    have hleft : ∫ x in (0 : ℝ)..(Real.exp (-3)), f x ≤ Real.exp (-Real.exp 3) := by
      have hbd : ∫ x in (0 : ℝ)..(Real.exp (-3)), f x ≤
          ∫ _ in (0 : ℝ)..(Real.exp (-3)), Real.exp (-Real.exp 3) := by
        apply intervalIntegral.integral_mono_on (Real.exp_pos _).le
          (f_continuous.intervalIntegrable _ _) intervalIntegrable_const
        intro x hx
        unfold f
        split_ifs with hx0
        · positivity
        · have hxpos : 0 < x := lt_of_not_ge hx0
          have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have h2 : Real.exp 3 ≤ 1 / x := by
            rw [le_div_iff₀ hxpos]
            have hx2 := hx.2
            have hmul := mul_le_mul_of_nonneg_left hx2 (Real.exp_pos 3).le
            rwa [← Real.exp_add, show (3 : ℝ) + -3 = 0 by norm_num, Real.exp_zero] at hmul
          have h3 : Real.exp (-1 / x) ≤ Real.exp (-Real.exp 3) := by
            rw [Real.exp_le_exp, neg_div]
            linarith
          calc
            Real.exp (-x) * Real.exp (-1 / x) ≤ 1 * Real.exp (-Real.exp 3) :=
              mul_le_mul h1 h3 (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-Real.exp 3) := one_mul _
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbd
      have he3le1 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      nlinarith [Real.exp_pos (-Real.exp 3)]
    have hright : ∫ x in (Real.exp 3)..(m : ℝ), f x ≤ Real.exp (-Real.exp 3) := by
      have hbd : ∫ x in (Real.exp 3)..(m : ℝ), f x ≤
          ∫ x in (Real.exp 3)..(m : ℝ), Real.exp (-x) := by
        apply intervalIntegral.integral_mono_on hm3 (f_continuous.intervalIntegrable _ _)
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)
        intro x _
        exact f_le_exp_neg x
      rw [integral_exp_neg] at hbd
      linarith [Real.exp_pos (-(m : ℝ))]
    rw [hsplit1, hsplit2, integral_f_eq_integral_g]
    linarith
  have hle : I ≤ (∫ t in (0 : ℝ)..3, g t) + 2 * Real.exp (-Real.exp 3) :=
    le_of_tendsto tendsto_integral_f_I hev
  linarith

/-! ### Part 3: Simpson's rule error bound and 4th derivative of g -/

private lemma simpson_error {f0 f1 f2 f3 f4 : ℝ → ℝ} {m h M : ℝ}
    (hh : 0 ≤ h)
    (hd0 : ∀ x, HasDerivAt f0 (f1 x) x)
    (hd1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hd2 : ∀ x, HasDerivAt f2 (f3 x) x)
    (hd3 : ∀ x, HasDerivAt f3 (f4 x) x)
    (hc4 : Continuous f4)
    (hb4 : ∀ x, |f4 x| ≤ M) :
    |(h / 3) * (f0 (m - h) + 4 * f0 m + f0 (m + h)) - ∫ t in (m - h)..(m + h), f0 t| ≤
      (h ^ 5 / 90) * M := by
  have hc0 : Continuous f0 := continuous_iff_continuousAt.2 fun x => (hd0 x).continuousAt
  let P : ℝ → ℝ := fun u => (u - h) ^ 3 * (3 * u + h) / 72
  let P1 : ℝ → ℝ := fun u => u * (u - h) ^ 2 / 6
  let P2 : ℝ → ℝ := fun u => (u - h) * (3 * u - h) / 6
  let P3 : ℝ → ℝ := fun u => u - 2 * h / 3
  let φ0 : ℝ → ℝ := fun u => f0 (m + u) + f0 (m - u)
  let φ1 : ℝ → ℝ := fun u => f1 (m + u) - f1 (m - u)
  let φ2 : ℝ → ℝ := fun u => f2 (m + u) + f2 (m - u)
  let φ3 : ℝ → ℝ := fun u => f3 (m + u) - f3 (m - u)
  let φ4 : ℝ → ℝ := fun u => f4 (m + u) + f4 (m - u)
  let F : ℝ → ℝ := fun u => P u * φ3 u - P1 u * φ2 u + P2 u * φ1 u - P3 u * φ0 u
  have hP : ∀ u, HasDerivAt P (P1 u) u := by
    intro u
    have hsub : HasDerivAt (fun x : ℝ => x - h) 1 u := (hasDerivAt_id u).sub_const h
    have hpow := hsub.pow 3
    have hlin : HasDerivAt (fun x : ℝ => 3 * x + h) (3 * 1) u :=
      ((hasDerivAt_id u).const_mul 3).add_const h
    refine ((hpow.mul hlin).div_const 72).congr_deriv ?_
    simp only [P1, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have hP1 : ∀ u, HasDerivAt P1 (P2 u) u := by
    intro u
    have hsub : HasDerivAt (fun x : ℝ => x - h) 1 u := (hasDerivAt_id u).sub_const h
    have hpow := hsub.pow 2
    refine (((hasDerivAt_id u).mul hpow).div_const 6).congr_deriv ?_
    simp only [P2, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hP2 : ∀ u, HasDerivAt P2 (P3 u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => x - h) 1 u := (hasDerivAt_id u).sub_const h
    have h2 : HasDerivAt (fun x : ℝ => 3 * x - h) (3 * 1) u :=
      ((hasDerivAt_id u).const_mul 3).sub_const h
    exact ((h1.mul h2).div_const 6).congr_deriv (by simp only [P3]; ring)
  have hP3 : ∀ u, HasDerivAt P3 1 u := by
    intro u
    exact (hasDerivAt_id u).sub_const (2 * h / 3)
  have hφ0 : ∀ u, HasDerivAt φ0 (φ1 u) u := by
    intro u
    have hp := (hd0 (m + u)).comp u ((hasDerivAt_id u).const_add m)
    have hm' := (hd0 (m - u)).comp u ((hasDerivAt_id u).const_sub m)
    exact (hp.add hm').congr_deriv (by simp only [φ1]; ring)
  have hφ1 : ∀ u, HasDerivAt φ1 (φ2 u) u := by
    intro u
    have hp := (hd1 (m + u)).comp u ((hasDerivAt_id u).const_add m)
    have hm' := (hd1 (m - u)).comp u ((hasDerivAt_id u).const_sub m)
    exact (hp.sub hm').congr_deriv (by simp only [φ2]; ring)
  have hφ2 : ∀ u, HasDerivAt φ2 (φ3 u) u := by
    intro u
    have hp := (hd2 (m + u)).comp u ((hasDerivAt_id u).const_add m)
    have hm' := (hd2 (m - u)).comp u ((hasDerivAt_id u).const_sub m)
    exact (hp.add hm').congr_deriv (by simp only [φ3]; ring)
  have hφ3 : ∀ u, HasDerivAt φ3 (φ4 u) u := by
    intro u
    have hp := (hd3 (m + u)).comp u ((hasDerivAt_id u).const_add m)
    have hm' := (hd3 (m - u)).comp u ((hasDerivAt_id u).const_sub m)
    exact (hp.sub hm').congr_deriv (by simp only [φ4]; ring)
  have hF : ∀ u ∈ Set.uIcc 0 h, HasDerivAt F (P u * φ4 u - φ0 u) u := by
    intro u _
    have h1 := (hP u).mul (hφ3 u)
    have h2 := (hP1 u).mul (hφ2 u)
    have h3 := (hP2 u).mul (hφ1 u)
    have h4 := (hP3 u).mul (hφ0 u)
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
  have hcP : Continuous P := by
    unfold P
    exact (((continuous_id.sub continuous_const).pow 3).mul
      ((continuous_const.mul continuous_id).add continuous_const)).div_const 72
  have hcφ4 : Continuous φ4 :=
    (hc4.comp (continuous_const.add continuous_id)).add (hc4.comp (continuous_const.sub continuous_id))
  have hcφ0 : Continuous φ0 :=
    (hc0.comp (continuous_const.add continuous_id)).add (hc0.comp (continuous_const.sub continuous_id))
  have hint_Pφ4 : IntervalIntegrable (fun u => P u * φ4 u) volume 0 h :=
    (hcP.mul hcφ4).intervalIntegrable 0 h
  have hint_φ0 : IntervalIntegrable φ0 volume 0 h := hcφ0.intervalIntegrable 0 h
  have hftc : ∫ u in (0 : ℝ)..h, (P u * φ4 u - φ0 u) = F h - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint_Pφ4.sub hint_φ0)
  have hFval : F h - F 0 = -(h / 3) * (f0 (m - h) + 4 * f0 m + f0 (m + h)) := by
    simp only [F, P, P1, P2, P3, φ0, φ1, φ2, φ3, add_zero, sub_zero]
    ring
  have hφ0_int : ∫ u in (0 : ℝ)..h, φ0 u = ∫ t in (m - h)..(m + h), f0 t := by
    have hadd : ∫ u in (0 : ℝ)..h, f0 (m + u) = ∫ t in m..(m + h), f0 t := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left f0 m (a := (0 : ℝ)) (b := h)
    have hsub : ∫ u in (0 : ℝ)..h, f0 (m - u) = ∫ t in (m - h)..m, f0 t := by
      simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left f0 m (a := (0 : ℝ)) (b := h)
    have hint1 : IntervalIntegrable (fun u => f0 (m + u)) volume 0 h :=
      (hc0.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
    have hint2 : IntervalIntegrable (fun u => f0 (m - u)) volume 0 h :=
      (hc0.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
    rw [show ∫ u in (0 : ℝ)..h, φ0 u =
        (∫ u in (0 : ℝ)..h, f0 (m + u)) + (∫ u in (0 : ℝ)..h, f0 (m - u)) from
      intervalIntegral.integral_add hint1 hint2]
    rw [hadd, hsub, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hc0.intervalIntegrable _ _) (hc0.intervalIntegrable _ _)
  have herr_eq : (h / 3) * (f0 (m - h) + 4 * f0 m + f0 (m + h)) - ∫ t in (m - h)..(m + h), f0 t =
      -(∫ u in (0 : ℝ)..h, P u * φ4 u) := by
    rw [intervalIntegral.integral_sub hint_Pφ4 hint_φ0] at hftc
    rw [hFval, hφ0_int] at hftc
    linarith
  rw [herr_eq, abs_neg]
  have hQ : ∫ u in (0 : ℝ)..h, (-P u) = h ^ 5 / 180 := by
    let Q : ℝ → ℝ := fun u => -(3 * u ^ 5 / 5 - 2 * h * u ^ 4 + 2 * h ^ 2 * u ^ 3 - h ^ 4 * u) / 72
    have hdQ : ∀ u ∈ Set.uIcc 0 h, HasDerivAt Q (-P u) u := by
      intro u _
      have h5 := ((hasDerivAt_pow 5 u).const_mul 3).div_const 5
      have h4' := (hasDerivAt_pow 4 u).const_mul (2 * h)
      have h3' := (hasDerivAt_pow 3 u).const_mul (2 * h ^ 2)
      have h1' := (hasDerivAt_id u).const_mul (h ^ 4)
      exact ((((h5.sub h4').add h3').sub h1').neg.div_const 72).congr_deriv (by simp only [P]; ring)
    have hint_negP : IntervalIntegrable (fun u => -P u) volume 0 h := hcP.neg.intervalIntegrable 0 h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ hint_negP]
    simp only [Q]; ring
  have hint_abs : IntervalIntegrable (fun u => |P u * φ4 u|) volume 0 h :=
    (hcP.mul hcφ4).abs.intervalIntegrable 0 h
  have hint_bd : IntervalIntegrable (fun u => (-P u) * (2 * M)) volume 0 h :=
    (hcP.neg.mul continuous_const).intervalIntegrable 0 h
  calc
    |∫ u in (0 : ℝ)..h, P u * φ4 u|
        ≤ ∫ u in (0 : ℝ)..h, |P u * φ4 u| :=
          intervalIntegral.abs_integral_le_integral_abs hh
    _ ≤ ∫ u in (0 : ℝ)..h, (-P u) * (2 * M) := by
          apply intervalIntegral.integral_mono_on hh hint_abs hint_bd
          intro u hu
          have hPnonpos : P u ≤ 0 := by
            unfold P
            have h1 : (u - h) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith [hu.2])
            have h2 : 0 ≤ 3 * u + h := by linarith [hu.1, hh]
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) (by norm_num)
          have hφ4bd : |φ4 u| ≤ 2 * M := by
            calc
              |f4 (m + u) + f4 (m - u)| ≤ |f4 (m + u)| + |f4 (m - u)| := abs_add_le _ _
              _ ≤ M + M := add_le_add (hb4 _) (hb4 _)
              _ = 2 * M := by ring
          rw [abs_mul, abs_of_nonpos hPnonpos]
          exact mul_le_mul_of_nonneg_left hφ4bd (by linarith)
    _ = (∫ u in (0 : ℝ)..h, (-P u)) * (2 * M) := intervalIntegral.integral_mul_const _ _
    _ = (h ^ 5 / 90) * M := by rw [hQ]; ring

private noncomputable def g1 (t : ℝ) : ℝ :=
  Real.sinh t * (2 - 4 * Real.cosh t) * Real.exp (-2 * Real.cosh t)

private noncomputable def g2 (t : ℝ) : ℝ :=
  (8 * Real.cosh t ^ 3 - 12 * Real.cosh t ^ 2 - 6 * Real.cosh t + 8) * Real.exp (-2 * Real.cosh t)

private noncomputable def g3 (t : ℝ) : ℝ :=
  Real.sinh t * (-16 * Real.cosh t ^ 3 + 48 * Real.cosh t ^ 2 - 12 * Real.cosh t - 22) *
    Real.exp (-2 * Real.cosh t)

private noncomputable def g4 (t : ℝ) : ℝ :=
  (32 * Real.cosh t ^ 5 - 160 * Real.cosh t ^ 4 + 136 * Real.cosh t ^ 3 +
    164 * Real.cosh t ^ 2 - 142 * Real.cosh t - 32) * Real.exp (-2 * Real.cosh t)

private lemma hasDerivAt_exp_neg2cosh (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-2 * Real.cosh x))
      (-2 * Real.sinh t * Real.exp (-2 * Real.cosh t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => -2 * Real.cosh x) (-2 * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul (-2)
  refine ((Real.hasDerivAt_exp (-2 * Real.cosh t)).comp t h1).congr_deriv ?_
  ring

private lemma hasDerivAt_g0 (t : ℝ) : HasDerivAt g (g1 t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.cosh x) (2 * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul 2
  refine (h1.mul (hasDerivAt_exp_neg2cosh t)).congr_deriv ?_
  simp only [g1]
  ring

private lemma hasDerivAt_g1 (t : ℝ) : HasDerivAt g1 (g2 t) t := by
  have hc := Real.hasDerivAt_cosh t
  have hs := Real.hasDerivAt_sinh t
  have hpoly : HasDerivAt (fun x : ℝ => 2 - 4 * Real.cosh x) (-(4 * Real.sinh t)) t :=
    (hc.const_mul 4).const_sub 2
  refine ((hs.mul hpoly).mul (hasDerivAt_exp_neg2cosh t)).congr_deriv ?_
  have hcs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  simp only [g2, Pi.mul_apply]
  ring_nf
  rw [hcs]
  ring

private lemma hasDerivAt_g2 (t : ℝ) : HasDerivAt g2 (g3 t) t := by
  have hc := Real.hasDerivAt_cosh t
  have h3 := (hc.pow 3).const_mul 8
  have h2 := (hc.pow 2).const_mul 12
  have h1 := hc.const_mul 6
  have hpoly := (((h3.sub h2).sub h1).add_const 8)
  refine (hpoly.mul (hasDerivAt_exp_neg2cosh t)).congr_deriv ?_
  simp only [g3, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma hasDerivAt_g3 (t : ℝ) : HasDerivAt g3 (g4 t) t := by
  have hc := Real.hasDerivAt_cosh t
  have hs := Real.hasDerivAt_sinh t
  have h3 := (hc.pow 3).const_mul (-16)
  have h2 := (hc.pow 2).const_mul 48
  have h1 := hc.const_mul 12
  have hpoly := (((h3.add h2).sub h1).sub_const 22)
  refine ((hs.mul hpoly).mul (hasDerivAt_exp_neg2cosh t)).congr_deriv ?_
  have hcs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  simp only [g4, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring_nf
  rw [hcs]
  ring

private lemma g4_continuous : Continuous g4 := by
  unfold g4
  have hc := Real.continuous_cosh
  exact ((((((continuous_const.mul (hc.pow 5)).sub (continuous_const.mul (hc.pow 4))).add
    (continuous_const.mul (hc.pow 3))).add (continuous_const.mul (hc.pow 2))).sub
    (continuous_const.mul hc)).sub continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul hc))

private lemma abs_g4_le_20 (t : ℝ) : |g4 t| ≤ 20 := by
  set c := Real.cosh t
  set u := c - 1
  have hu : 0 ≤ u := sub_nonneg.2 (Real.one_le_cosh t)
  have he2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have he2u : 1 + 2 * u + 2 * u ^ 2 + 4 / 3 * u ^ 3 + 2 / 3 * u ^ 4 + 4 / 15 * u ^ 5 ≤
      Real.exp (2 * u) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have he2c : 7 * (1 + 2 * u + 2 * u ^ 2 + 4 / 3 * u ^ 3 + 2 / 3 * u ^ 4 + 4 / 15 * u ^ 5) ≤
      Real.exp (2 * c) := by
    have hEq : Real.exp (2 * c) = Real.exp 2 * Real.exp (2 * u) := by
      rw [← Real.exp_add]; congr 1; simp only [u]; ring
    rw [hEq]
    have hpos : 0 ≤ 1 + 2 * u + 2 * u ^ 2 + 4 / 3 * u ^ 3 + 2 / 3 * u ^ 4 + 4 / 15 * u ^ 5 := by
      positivity
    exact mul_le_mul he2 he2u hpos (Real.exp_pos 2).le
  have hpoly_eq : 32 * c ^ 5 - 160 * c ^ 4 + 136 * c ^ 3 + 164 * c ^ 2 - 142 * c - 32 =
      -2 + 114 * u - 68 * u ^ 2 - 184 * u ^ 3 + 32 * u ^ 5 := by
    simp only [u]; ring
  have habs_poly :
      |32 * c ^ 5 - 160 * c ^ 4 + 136 * c ^ 3 + 164 * c ^ 2 - 142 * c - 32| ≤
      20 * (7 * (1 + 2 * u + 2 * u ^ 2 + 4 / 3 * u ^ 3 + 2 / 3 * u ^ 4 + 4 / 15 * u ^ 5)) := by
    rw [hpoly_eq, abs_le]
    constructor
    · have hnonneg : 0 ≤ 138 + 394 * u + 212 * u ^ 2 + 8 / 3 * u ^ 3 +
          280 / 3 * u ^ 4 + 208 / 3 * u ^ 5 := by positivity
      linarith
    · have hnonneg : 0 ≤ 142 + 166 * u + 348 * u ^ 2 + 1112 / 3 * u ^ 3 +
          280 / 3 * u ^ 4 + 16 / 3 * u ^ 5 := by positivity
      linarith
  have hmain : |32 * c ^ 5 - 160 * c ^ 4 + 136 * c ^ 3 + 164 * c ^ 2 - 142 * c - 32| ≤
      20 * Real.exp (2 * c) := habs_poly.trans (by linarith)
  unfold g4
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmul := mul_le_mul_of_nonneg_right hmain (Real.exp_pos (-2 * c)).le
  calc
    |32 * c ^ 5 - 160 * c ^ 4 + 136 * c ^ 3 + 164 * c ^ 2 - 142 * c - 32| *
        Real.exp (-2 * c)
        ≤ 20 * Real.exp (2 * c) * Real.exp (-2 * c) := hmul
    _ = 20 := by
          rw [mul_assoc, ← Real.exp_add, show 2 * c + -2 * c = 0 by ring, Real.exp_zero, mul_one]

private def simpW (N k : ℕ) : ℕ :=
  if k = 0 ∨ k = 2 * N then 1 else if k % 2 = 1 then 4 else 2

private lemma simpson_sum_rew (F : ℕ → ℝ) : ∀ N : ℕ, 1 ≤ N →
    ∑ j ∈ range N, (F (2 * j) + 4 * F (2 * j + 1) + F (2 * j + 2)) =
      ∑ k ∈ range (2 * N + 1), (simpW N k : ℝ) * F k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ, simpW]
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∑ k ∈ range (2 * N + 1), (simpW (N + 1) k : ℝ) * F k =
        (∑ k ∈ range (2 * N), (simpW (N + 1) k : ℝ) * F k) +
          (simpW (N + 1) (2 * N) : ℝ) * F (2 * N) := Finset.sum_range_succ _ _
    have hsplit' : ∑ k ∈ range (2 * N + 1), (simpW N k : ℝ) * F k =
        (∑ k ∈ range (2 * N), (simpW N k : ℝ) * F k) +
          (simpW N (2 * N) : ℝ) * F (2 * N) := Finset.sum_range_succ _ _
    have hsame : ∑ k ∈ range (2 * N), (simpW (N + 1) k : ℝ) * F k =
        ∑ k ∈ range (2 * N), (simpW N k : ℝ) * F k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkl : k < 2 * N := Finset.mem_range.1 hk
      have hne1 : k ≠ 2 * N := by omega
      have hne2 : k ≠ 2 * (N + 1) := by omega
      simp only [simpW, hne1, hne2, or_false]
    have hw1 : simpW N (2 * N) = 1 := by simp [simpW]
    have hw2 : simpW (N + 1) (2 * N) = 2 := by
      have h1 : 2 * N ≠ 0 := by omega
      have h2 : 2 * N ≠ 2 * (N + 1) := by omega
      simp [simpW, h1, h2]
    have hw3 : simpW (N + 1) (2 * N + 1) = 4 := by
      have h2 : 2 * N + 1 ≠ 2 * (N + 1) := by omega
      have h3 : (2 * N + 1) % 2 = 1 := by omega
      simp [simpW, h2, h3]
    have hw4 : simpW (N + 1) (2 * N + 1 + 1) = 1 := by
      have h2 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
      simp [simpW, h2]
    rw [hsplit, hsplit', hsame, hw1, hw2, hw3, hw4]
    push_cast
    ring

private lemma composite_simpson_bound :
    |(1 / 150 : ℝ) * (∑ k ∈ range 151, (simpW 75 k : ℝ) * g ((k : ℝ) / 50)) -
      ∫ t in (0 : ℝ)..3, g t| ≤ 1 / 18750000 := by
  have hpart : ∫ t in (0 : ℝ)..3, g t =
      ∑ j ∈ range 75, ∫ t in ((2 * (j : ℝ)) / 50)..((2 * (j : ℝ) + 2) / 50), g t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
      (a := fun j : ℕ => (2 * (j : ℝ)) / 50) (n := 75)
      (fun j _ => g_continuous.intervalIntegrable _ _)
    norm_num at hadj
    rw [← hadj]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hrew : (1 / 150 : ℝ) * (∑ k ∈ range 151, (simpW 75 k : ℝ) * g ((k : ℝ) / 50)) =
      ∑ j ∈ range 75, ((1 / 50 : ℝ) / 3) *
        (g ((2 * (j : ℝ)) / 50) + 4 * g ((2 * (j : ℝ) + 1) / 50) + g ((2 * (j : ℝ) + 2) / 50)) := by
    rw [← simpson_sum_rew (fun k : ℕ => g ((k : ℝ) / 50)) 75 (by norm_num)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hrew, hpart, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ range 75, (((1 / 50 : ℝ) / 3) *
        (g ((2 * (j : ℝ)) / 50) + 4 * g ((2 * (j : ℝ) + 1) / 50) + g ((2 * (j : ℝ) + 2) / 50)) -
        ∫ t in ((2 * (j : ℝ)) / 50)..((2 * (j : ℝ) + 2) / 50), g t)|
        ≤ ∑ j ∈ range 75, |((1 / 50 : ℝ) / 3) *
            (g ((2 * (j : ℝ)) / 50) + 4 * g ((2 * (j : ℝ) + 1) / 50) + g ((2 * (j : ℝ) + 2) / 50)) -
            ∫ t in ((2 * (j : ℝ)) / 50)..((2 * (j : ℝ) + 2) / 50), g t| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range 75, (((1 / 50 : ℝ) ^ 5 / 90) * 20) := by
          apply Finset.sum_le_sum
          intro j _
          have hs := simpson_error (m := (2 * (j : ℝ) + 1) / 50) (h := 1 / 50) (M := 20)
            (by norm_num) hasDerivAt_g0 hasDerivAt_g1 hasDerivAt_g2 hasDerivAt_g3
            g4_continuous abs_g4_le_20
          have hm1 : (2 * (j : ℝ) + 1) / 50 - 1 / 50 = (2 * (j : ℝ)) / 50 := by ring
          have hm2 : (2 * (j : ℝ) + 1) / 50 + 1 / 50 = (2 * (j : ℝ) + 2) / 50 := by ring
          rwa [hm1, hm2] at hs
    _ = 1 / 18750000 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num

/-! ### Part 4: Certified fixed-point interval arithmetic -/

private def B : ℕ := 10 ^ 12

private lemma B_pos : (0 : ℝ) < (B : ℝ) := by norm_num [B]

private def mulLo (a b : ℕ) : ℕ := (a * b) / B
private def mulHi (a b : ℕ) : ℕ := (a * b + B - 1) / B
private def invLo (hi : ℕ) : ℕ := (B * B) / hi
private def invHi (lo : ℕ) : ℕ := (B * B + lo - 1) / lo

private lemma nat_div_le_real (n d : ℕ) (hd : 0 < d) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Nat.div_mul_le_self n d

private lemma real_le_nat_ceil_div (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have h : n ≤ ((n + d - 1) / d) * d := by
    have h1 := Nat.div_add_mod (n + d - 1) d
    have h2 := Nat.mod_lt (n + d - 1) hd
    have h3 := Nat.mul_comm d ((n + d - 1) / d)
    omega
  exact_mod_cast h

private lemma iv_mulLo {x y : ℝ} {a b : ℕ} (hx : (a : ℝ) / B ≤ x) (hy : (b : ℝ) / B ≤ y) :
    (mulLo a b : ℝ) / B ≤ x * y := by
  have hB : 0 < B := by norm_num [B]
  calc
    (mulLo a b : ℝ) / B ≤ (((a * b : ℕ) : ℝ) / B) / B := by
      gcongr; exact nat_div_le_real (a * b) B hB
    _ = ((a : ℝ) / B) * ((b : ℝ) / B) := by push_cast; ring
    _ ≤ x * y := mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)

private lemma iv_mulHi {x y : ℝ} {a b : ℕ} (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / B) (hy : y ≤ (b : ℝ) / B) :
    x * y ≤ (mulHi a b : ℝ) / B := by
  have hB : 0 < B := by norm_num [B]
  calc
    x * y ≤ ((a : ℝ) / B) * ((b : ℝ) / B) := mul_le_mul hx hy hy0 (by positivity)
    _ = (((a * b : ℕ) : ℝ) / B) / B := by push_cast; ring
    _ ≤ (mulHi a b : ℝ) / B := by
      gcongr; exact real_le_nat_ceil_div (a * b) B hB

private lemma iv_invLo {x : ℝ} {hi : ℕ} (hx0 : 0 < x) (hx : x ≤ (hi : ℝ) / B) :
    (invLo hi : ℝ) / B ≤ x⁻¹ := by
  have hhi : 0 < hi := by
    by_contra h0
    have h0' : hi = 0 := by omega
    subst h0'
    simp only [Nat.cast_zero, zero_div] at hx
    linarith
  have hhi' : (0 : ℝ) < hi := by exact_mod_cast hhi
  calc
    (invLo hi : ℝ) / B ≤ (((B * B : ℕ) : ℝ) / hi) / B := by
      gcongr; exact nat_div_le_real (B * B) hi hhi
    _ = ((hi : ℝ) / B)⁻¹ := by push_cast; field_simp [B_pos.ne', hhi'.ne']
    _ ≤ x⁻¹ := inv_anti₀ hx0 hx

private lemma iv_invHi {x : ℝ} {lo : ℕ} (hlo : 0 < lo) (hx : (lo : ℝ) / B ≤ x) :
    x⁻¹ ≤ (invHi lo : ℝ) / B := by
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hloB : (0 : ℝ) < (lo : ℝ) / B := div_pos hlo' B_pos
  calc
    x⁻¹ ≤ ((lo : ℝ) / B)⁻¹ := inv_anti₀ hloB hx
    _ = (((B * B : ℕ) : ℝ) / lo) / B := by push_cast; field_simp [B_pos.ne', hlo'.ne']
    _ ≤ (invHi lo : ℝ) / B := by
      gcongr; exact real_le_nat_ceil_div (B * B) lo hlo

private lemma exp_neg_alt_bound (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ m * (Real.exp (-x) - ∑ j ∈ range m, (-x) ^ j / j.factorial) := by
  induction m generalizing x with
  | zero => simp; positivity
  | succ m ih =>
    let R : ℝ → ℝ := fun t =>
      (-1 : ℝ) ^ (m + 1) * (Real.exp (-t) - ∑ j ∈ range (m + 1), (-t) ^ j / j.factorial)
    have hR0 : R 0 = 0 := by
      simp only [R, neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp [Nat.factorial]
    have hRd : ∀ t : ℝ, HasDerivAt R
        ((-1 : ℝ) ^ m * (Real.exp (-t) - ∑ j ∈ range m, (-t) ^ j / j.factorial)) t := by
      intro t
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      have hsum : HasDerivAt (fun y : ℝ => ∑ j ∈ range (m + 1), (-y) ^ j / j.factorial)
          (-(∑ j ∈ range m, (-t) ^ j / j.factorial)) t := by
        have hrew : (fun y : ℝ => ∑ j ∈ range (m + 1), (-y) ^ j / j.factorial) =
            fun y : ℝ => (∑ j ∈ range m, (-y) ^ (j + 1) / (j + 1).factorial) + 1 := by
          ext y
          rw [Finset.sum_range_succ']
          simp [Nat.factorial]
        rw [hrew]
        have hterm : ∀ j ∈ range m,
            HasDerivAt (fun y : ℝ => (-y) ^ (j + 1) / ((j + 1).factorial : ℝ))
              (-((-t) ^ j / (j.factorial : ℝ))) t := by
          intro j _
          have h1 := ((hasDerivAt_pow (j + 1) (-t)).comp t (hasDerivAt_neg t)).div_const
            ((j + 1).factorial : ℝ)
          refine h1.congr_deriv ?_
          rw [Nat.factorial_succ]
          push_cast
          have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
        have hsum' := (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
        refine hsum'.congr_deriv ?_
        simp [Finset.sum_neg_distrib]
      refine ((hexp.sub hsum).const_mul ((-1 : ℝ) ^ (m + 1))).congr_deriv ?_
      rw [pow_succ]
      ring
    have hmono : MonotoneOn R (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.2 fun t => (hRd t).continuousAt).continuousOn
      · exact fun t _ => (hRd t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hRd t).deriv]
        exact ih t (le_of_lt ht)
    have hle := hmono (Set.mem_Ici.2 le_rfl) hx hx
    rwa [hR0] at hle

private noncomputable def hornerExact (x : ℝ) : ℕ → ℝ → ℝ
  | 0, u => u
  | k + 1, u => hornerExact x k (1 - x * u / ((k : ℝ) + 1))

private lemma hornerExact_eq (x : ℝ) : ∀ (k : ℕ) (u : ℝ),
    hornerExact x k u = (∑ j ∈ range k, (-x) ^ j / j.factorial) + (-x) ^ k / k.factorial * u := by
  intro k
  induction k with
  | zero => intro u; simp [hornerExact]
  | succ k ih =>
    intro u
    simp only [hornerExact, ih, Finset.sum_range_succ, Nat.factorial_succ]
    push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hne, hfac]
    ring

private def expUnitBound (scale r : ℕ) (isLo : Bool) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u =>
    let d := scale * (k + 1)
    let u' := if isLo then scale - (r * u + d - 1) / d else scale - (r * u) / d
    expUnitBound scale r (!isLo) k u'

private lemma expUnitBound_spec (scale : ℕ) (hscale : 0 < scale) (r : ℕ) (hr : r ≤ scale) :
    ∀ (k : ℕ) (isLo : Bool) (u : ℕ) (v : ℝ),
      u ≤ scale → 0 ≤ v → v ≤ 1 →
      (if isLo then v ≤ (u : ℝ) / scale else (u : ℝ) / scale ≤ v) →
      if (if k % 2 = 0 then isLo else !isLo) then
        hornerExact ((r : ℝ) / scale) k v ≤ (expUnitBound scale r isLo k u : ℝ) / scale
      else
        (expUnitBound scale r isLo k u : ℝ) / scale ≤ hornerExact ((r : ℝ) / scale) k v := by
  have hs_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  intro k
  induction k with
  | zero =>
    intro isLo u v _ _ _ h
    simpa [hornerExact, expUnitBound] using h
  | succ k ih =>
    intro isLo u v hu hv0 hv1 hcmp
    have hd_pos : 0 < scale * (k + 1) := Nat.mul_pos hscale (Nat.succ_pos k)
    have hd_cast : ((scale * (k + 1) : ℕ) : ℝ) = (scale : ℝ) * ((k : ℝ) + 1) := by
      push_cast; ring
    have hru_le : r * u ≤ scale * (scale * (k + 1)) :=
      (Nat.mul_le_mul hr hu).trans
        (Nat.mul_le_mul_left scale (Nat.le_mul_of_pos_right scale (Nat.succ_pos k)))
    have hv'0 : 0 ≤ 1 - ((r : ℝ) / scale) * v / ((k : ℝ) + 1) := by
      have hrB : (r : ℝ) / scale ≤ 1 := (div_le_one hs_pos).2 (by exact_mod_cast hr)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul : ((r : ℝ) / scale) * v ≤ 1 := by nlinarith
      have hdiv : ((r : ℝ) / scale) * v / ((k : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (hmul.trans hk1)
      linarith
    have hv'1 : 1 - ((r : ℝ) / scale) * v / ((k : ℝ) + 1) ≤ 1 := by
      have hnn : 0 ≤ ((r : ℝ) / scale) * v / ((k : ℝ) + 1) := by positivity
      linarith
    cases isLo with
    | true =>
      simp only [if_true] at hcmp
      have hq_le : (r * u + scale * (k + 1) - 1) / (scale * (k + 1)) ≤ scale := by
        have hlt : r * u + scale * (k + 1) - 1 < (scale + 1) * (scale * (k + 1)) := by
          have hadd : scale * (scale * (k + 1)) + scale * (k + 1) =
              (scale + 1) * (scale * (k + 1)) := by ring
          omega
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd_pos).2 hlt)
      have hq_real : ((r * u : ℕ) : ℝ) / (scale * (k + 1) : ℕ) ≤
          (((r * u + scale * (k + 1) - 1) / (scale * (k + 1)) : ℕ) : ℝ) :=
        real_le_nat_ceil_div (r * u) (scale * (k + 1)) hd_pos
      have hstep : ((scale - (r * u + scale * (k + 1) - 1) / (scale * (k + 1)) : ℕ) : ℝ) / scale ≤
          1 - ((r : ℝ) / scale) * v / ((k : ℝ) + 1) := by
        rw [Nat.cast_sub hq_le, sub_div, div_self hs_pos.ne']
        have h1 : ((r : ℝ) / scale) * v / ((k : ℝ) + 1) ≤
            ((r : ℝ) / scale) * ((u : ℝ) / scale) / ((k : ℝ) + 1) := by gcongr
        have h2 : ((r : ℝ) / scale) * ((u : ℝ) / scale) / ((k : ℝ) + 1) =
            (((r * u : ℕ) : ℝ) / (scale * (k + 1) : ℕ)) / scale := by
          rw [hd_cast]; push_cast; field_simp [hs_pos.ne']
        have h3 : (((r * u : ℕ) : ℝ) / (scale * (k + 1) : ℕ)) / scale ≤
            (((r * u + scale * (k + 1) - 1) / (scale * (k + 1)) : ℕ) : ℝ) / scale := by gcongr
        linarith
      have hres := ih false (scale - (r * u + scale * (k + 1) - 1) / (scale * (k + 1)))
        (1 - ((r : ℝ) / scale) * v / ((k : ℝ) + 1)) (Nat.sub_le scale _) hv'0 hv'1
        (by simpa using hstep)
      have hpar : (if k % 2 = 0 then false else !false) =
          (if (k + 1) % 2 = 0 then true else false) := by
        by_cases h : k % 2 = 0 <;> simp [h] <;> omega
      rw [hpar] at hres
      simpa only [expUnitBound, hornerExact, if_true, Bool.not_true] using hres
    | false =>
      simp only [Bool.false_eq_true, if_false] at hcmp
      have hq_le : (r * u) / (scale * (k + 1)) ≤ scale :=
        Nat.div_le_of_le_mul (hru_le.trans_eq (mul_comm scale (scale * (k + 1))))
      have hq_real : (((r * u) / (scale * (k + 1)) : ℕ) : ℝ) ≤
          ((r * u : ℕ) : ℝ) / (scale * (k + 1) : ℕ) :=
        nat_div_le_real (r * u) (scale * (k + 1)) hd_pos
      have hstep : 1 - ((r : ℝ) / scale) * v / ((k : ℝ) + 1) ≤
          ((scale - (r * u) / (scale * (k + 1)) : ℕ) : ℝ) / scale := by
        rw [Nat.cast_sub hq_le, sub_div, div_self hs_pos.ne']
        have h1 : ((r : ℝ) / scale) * ((u : ℝ) / scale) / ((k : ℝ) + 1) ≤
            ((r : ℝ) / scale) * v / ((k : ℝ) + 1) := by gcongr
        have h2 : ((r : ℝ) / scale) * ((u : ℝ) / scale) / ((k : ℝ) + 1) =
            (((r * u : ℕ) : ℝ) / (scale * (k + 1) : ℕ)) / scale := by
          rw [hd_cast]; push_cast; field_simp [hs_pos.ne']
        have h3 : (((r * u) / (scale * (k + 1)) : ℕ) : ℝ) / scale ≤
            (((r * u : ℕ) : ℝ) / (scale * (k + 1) : ℕ)) / scale := by gcongr
        linarith
      have hres := ih true (scale - (r * u) / (scale * (k + 1)))
        (1 - ((r : ℝ) / scale) * v / ((k : ℝ) + 1)) (Nat.sub_le scale _) hv'0 hv'1
        (by simpa using hstep)
      have hpar : (if k % 2 = 0 then true else !true) =
          (if (k + 1) % 2 = 0 then false else true) := by
        by_cases h : k % 2 = 0 <;> simp [h] <;> omega
      rw [hpar] at hres
      simpa only [expUnitBound, hornerExact, Bool.false_eq_true, if_false, Bool.not_false] using hres

private def eUnitLo (r : ℕ) : ℕ := expUnitBound B r false 16 0
private def eUnitHi (r : ℕ) : ℕ := expUnitBound B r true 16 B

private lemma eUnitLo_le (r : ℕ) (hr : r ≤ B) :
    (eUnitLo r : ℝ) / B ≤ Real.exp (-((r : ℝ) / B)) := by
  have h1 := expUnitBound_spec B (by norm_num [B]) r hr 16 false 0 0 (Nat.zero_le B) le_rfl
    zero_le_one (by simp)
  simp only [show (16 : ℕ) % 2 = 0 by decide, if_true, Bool.false_eq_true, if_false] at h1
  rw [hornerExact_eq, mul_zero, add_zero] at h1
  have h2 := exp_neg_alt_bound 16 ((r : ℝ) / B) (by positivity)
  rw [show (-1 : ℝ) ^ 16 = 1 by norm_num, one_mul] at h2
  exact h1.trans (by linarith)

private lemma le_eUnitHi (r : ℕ) (hr : r ≤ B) :
    Real.exp (-((r : ℝ) / B)) ≤ (eUnitHi r : ℝ) / B := by
  have h1 := expUnitBound_spec B (by norm_num [B]) r hr 16 true B 1 le_rfl zero_le_one le_rfl
    (by simp [div_self B_pos.ne'])
  simp only [show (16 : ℕ) % 2 = 0 by decide, if_true] at h1
  rw [hornerExact_eq, mul_one, ← Finset.sum_range_succ] at h1
  have h2 := exp_neg_alt_bound 17 ((r : ℝ) / B) (by positivity)
  rw [show (-1 : ℝ) ^ 17 = -1 by norm_num] at h2
  exact (by linarith : Real.exp (-((r : ℝ) / B)) ≤ _).trans h1

private def e1Lo : ℕ := 367879441170
private def e1Hi : ℕ := 367879441173

private lemma e1Lo_le : (e1Lo : ℝ) / B ≤ Real.exp (-1) := by
  have hd : e1Lo ≤ eUnitLo B := by decide
  have h1 : (e1Lo : ℝ) / B ≤ (eUnitLo B : ℝ) / B := by gcongr
  have h2 := eUnitLo_le B le_rfl
  rw [div_self B_pos.ne'] at h2
  exact h1.trans h2

private lemma le_e1Hi : Real.exp (-1) ≤ (e1Hi : ℝ) / B := by
  have hd : eUnitHi B ≤ e1Hi := by decide
  have h1 : (eUnitHi B : ℝ) / B ≤ (e1Hi : ℝ) / B := by gcongr
  have h2 := le_eUnitHi B le_rfl
  rw [div_self B_pos.ne'] at h2
  exact h2.trans h1

private def powLo (a : ℕ) : ℕ → ℕ
  | 0 => B
  | n + 1 => mulLo (powLo a n) a

private def powHi (a : ℕ) : ℕ → ℕ
  | 0 => B
  | n + 1 => mulHi (powHi a n) a

private lemma powLo_le {x : ℝ} {a : ℕ} (ha : (a : ℝ) / B ≤ x) :
    ∀ n : ℕ, (powLo a n : ℝ) / B ≤ x ^ n := by
  intro n
  induction n with
  | zero => simp [powLo, div_self B_pos.ne']
  | succ n ih =>
    rw [powLo, pow_succ]
    exact iv_mulLo ih ha

private lemma le_powHi {x : ℝ} {a : ℕ} (hx0 : 0 ≤ x) (ha : x ≤ (a : ℝ) / B) :
    ∀ n : ℕ, x ^ n ≤ (powHi a n : ℝ) / B := by
  intro n
  induction n with
  | zero => simp [powHi, div_self B_pos.ne']
  | succ n ih =>
    rw [powHi, pow_succ]
    exact iv_mulHi hx0 ih ha

private def expNegQLo (q : ℕ) : ℕ := mulLo (powLo e1Lo (q / B)) (eUnitLo (q % B))
private def expNegQHi (q : ℕ) : ℕ := mulHi (powHi e1Hi (q / B)) (eUnitHi (q % B))

private lemma exp_neg_div_B_split (q : ℕ) :
    Real.exp (-((q : ℝ) / B)) = (Real.exp (-1)) ^ (q / B) * Real.exp (-((q % B : ℕ) : ℝ) / B) := by
  have hdiv : q = B * (q / B) + q % B := (Nat.div_add_mod q B).symm
  have hreal : -((q : ℝ) / B) = ((q / B : ℕ) : ℝ) * (-1) + -((q % B : ℕ) : ℝ) / B := by
    have hq : (q : ℝ) = (B : ℝ) * ((q / B : ℕ) : ℝ) + ((q % B : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [hq]
    field_simp [B_pos.ne']
    ring
  rw [hreal, Real.exp_add, Real.exp_nat_mul]

private lemma expNegQLo_le (q : ℕ) :
    (expNegQLo q : ℝ) / B ≤ Real.exp (-((q : ℝ) / B)) := by
  have hB : 0 < B := by norm_num [B]
  rw [exp_neg_div_B_split q, expNegQLo]
  have h2 := eUnitLo_le (q % B) (Nat.le_of_lt (Nat.mod_lt q hB))
  rw [← neg_div] at h2
  exact iv_mulLo (powLo_le e1Lo_le (q / B)) h2

private lemma le_expNegQHi (q : ℕ) :
    Real.exp (-((q : ℝ) / B)) ≤ (expNegQHi q : ℝ) / B := by
  have hB : 0 < B := by norm_num [B]
  rw [exp_neg_div_B_split q, expNegQHi]
  have h2 := le_eUnitHi (q % B) (Nat.le_of_lt (Nat.mod_lt q hB))
  rw [← neg_div] at h2
  exact iv_mulHi (Real.exp_pos _).le (le_powHi (Real.exp_pos _).le le_e1Hi (q / B)) h2

private lemma psi_antitoneOn : AntitoneOn (fun y : ℝ => y * Real.exp (-y)) (Set.Ici 1) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x * Real.exp (-x)) ((1 - y) * Real.exp (-y)) y := by
    intro y
    have h1 := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    refine ((hasDerivAt_id y).mul h1).congr_deriv ?_
    simp only [Function.comp_apply, id_eq]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
  · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
  · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.1 hy]) (Real.exp_pos _).le

private def gLoTerm (k : ℕ) : ℕ :=
  let q := k * (B / 50)
  let emLo := expNegQLo q
  let emHi := expNegQHi q
  let epHi := invHi emLo
  let yHi := epHi + emHi
  simpW 75 k * mulLo yHi (expNegQLo yHi)

private def gHiTerm (k : ℕ) : ℕ :=
  let q := k * (B / 50)
  let emLo := expNegQLo q
  let emHi := expNegQHi q
  let epLo := invLo emHi
  let yLo := max B (epLo + emLo)
  simpW 75 k * mulHi yLo (expNegQHi yLo)

private def treeSum (F : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else F lo
  | d + 1, lo, len =>
    if len ≤ 1 then (if len = 0 then 0 else F lo)
    else
      let half := len / 2
      treeSum F d lo half + treeSum F d (lo + half) (len - half)

private lemma treeSum_eq (F : ℕ → ℕ) : ∀ (d lo len : ℕ), len ≤ 2 ^ d →
    treeSum F d lo len = ∑ i ∈ range len, F (lo + i) := by
  intro d
  induction d with
  | zero =>
    intro lo len hlen
    have : len = 0 ∨ len = 1 := by simp at hlen; omega
    rcases this with rfl | rfl <;> simp [treeSum]
  | succ d ih =>
    intro lo len hlen
    simp only [treeSum]
    split_ifs with h1 h0
    · subst h0; simp
    · have : len = 1 := by omega
      subst this; simp
    · have hhalf : len / 2 ≤ 2 ^ d := by
        rw [pow_succ] at hlen; omega
      have hrem : len - len / 2 ≤ 2 ^ d := by
        rw [pow_succ] at hlen; omega
      rw [ih lo (len / 2) hhalf, ih (lo + len / 2) (len - len / 2) hrem]
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega

private lemma emLo_pos_all : ∀ k < 151, 0 < expNegQLo (k * (B / 50)) := by
  have hzero : treeSum (fun k => if 0 < expNegQLo (k * (B / 50)) then 0 else 1) 8 0 151 = 0 := by
    decide
  rw [treeSum_eq _ 8 0 151 (by norm_num)] at hzero
  intro k hk
  have hterm : (if 0 < expNegQLo ((0 + k) * (B / 50)) then 0 else 1) = 0 :=
    (Finset.sum_eq_zero_iff.1 hzero) k (Finset.mem_range.2 hk)
  simp only [zero_add] at hterm
  by_contra h
  simp [h] at hterm

private lemma gLoTerm_le (k : ℕ) (hk : k < 151) :
    (gLoTerm k : ℝ) / B ≤ (simpW 75 k : ℝ) * g ((k : ℝ) / 50) := by
  set q := k * (B / 50)
  have hq_real : (q : ℝ) / B = (k : ℝ) / 50 := by
    simp only [q, B]; norm_num; ring
  have hemLo : (expNegQLo q : ℝ) / B ≤ Real.exp (-((k : ℝ) / 50)) := by
    simpa only [hq_real] using expNegQLo_le q
  have hemHi : Real.exp (-((k : ℝ) / 50)) ≤ (expNegQHi q : ℝ) / B := by
    simpa only [hq_real] using le_expNegQHi q
  have hpos : 0 < expNegQLo q := emLo_pos_all k hk
  have hepHi : Real.exp ((k : ℝ) / 50) ≤ (invHi (expNegQLo q) : ℝ) / B := by
    have h := iv_invHi hpos hemLo
    rwa [Real.exp_neg, inv_inv] at h
  set yHi := invHi (expNegQLo q) + expNegQHi q
  have hy_le : Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) ≤ (yHi : ℝ) / B := by
    simp only [yHi, Nat.cast_add, add_div]
    linarith
  have hy1 : 1 ≤ Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) := by
    have hc := Real.one_le_cosh ((k : ℝ) / 50)
    have h2 : 2 * Real.cosh ((k : ℝ) / 50) = Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) := by
      rw [Real.cosh_eq]; ring
    linarith
  have hpsi : ((yHi : ℝ) / B) * Real.exp (-((yHi : ℝ) / B)) ≤ g ((k : ℝ) / 50) := by
    rw [g_eq_exp]
    exact psi_antitoneOn hy1 (hy1.trans hy_le) hy_le
  have hmul : (mulLo yHi (expNegQLo yHi) : ℝ) / B ≤ ((yHi : ℝ) / B) * Real.exp (-((yHi : ℝ) / B)) :=
    iv_mulLo le_rfl (expNegQLo_le yHi)
  simp only [gLoTerm, Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hmul.trans hpsi) (Nat.cast_nonneg _)

private lemma le_gHiTerm (k : ℕ) :
    (simpW 75 k : ℝ) * g ((k : ℝ) / 50) ≤ (gHiTerm k : ℝ) / B := by
  set q := k * (B / 50)
  have hq_real : (q : ℝ) / B = (k : ℝ) / 50 := by
    simp only [q, B]; norm_num; ring
  have hemLo : (expNegQLo q : ℝ) / B ≤ Real.exp (-((k : ℝ) / 50)) := by
    simpa only [hq_real] using expNegQLo_le q
  have hemHi : Real.exp (-((k : ℝ) / 50)) ≤ (expNegQHi q : ℝ) / B := by
    simpa only [hq_real] using le_expNegQHi q
  have hepLo : (invLo (expNegQHi q) : ℝ) / B ≤ Real.exp ((k : ℝ) / 50) := by
    have h := iv_invLo (Real.exp_pos _) hemHi
    rwa [Real.exp_neg, inv_inv] at h
  set yLo := max B (invLo (expNegQHi q) + expNegQLo q)
  have hy1 : 1 ≤ Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) := by
    have hc := Real.one_le_cosh ((k : ℝ) / 50)
    have h2 : 2 * Real.cosh ((k : ℝ) / 50) = Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) := by
      rw [Real.cosh_eq]; ring
    linarith
  have hyLo_ge1 : (1 : ℝ) ≤ (yLo : ℝ) / B := by
    rw [one_le_div B_pos]
    exact_mod_cast le_max_left B _
  have hyLo_le : (yLo : ℝ) / B ≤ Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) := by
    rw [div_le_iff₀ B_pos]
    have h1 : (B : ℝ) ≤ (Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50))) * B := by nlinarith
    have h2 : ((invLo (expNegQHi q) + expNegQLo q : ℕ) : ℝ) ≤
        (Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50))) * B := by
      have : ((invLo (expNegQHi q) + expNegQLo q : ℕ) : ℝ) / B ≤
          Real.exp ((k : ℝ) / 50) + Real.exp (-((k : ℝ) / 50)) := by
        rw [Nat.cast_add, add_div]; linarith
      rwa [div_le_iff₀ B_pos] at this
    simp only [yLo, Nat.cast_max]
    exact max_le h1 h2
  have hpsi : g ((k : ℝ) / 50) ≤ ((yLo : ℝ) / B) * Real.exp (-((yLo : ℝ) / B)) := by
    rw [g_eq_exp]
    exact psi_antitoneOn hyLo_ge1 hy1 hyLo_le
  have hmul : ((yLo : ℝ) / B) * Real.exp (-((yLo : ℝ) / B)) ≤ (mulHi yLo (expNegQHi yLo) : ℝ) / B :=
    iv_mulHi (Real.exp_pos _).le le_rfl (le_expNegQHi yLo)
  simp only [gHiTerm, Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hpsi.trans hmul) (Nat.cast_nonneg _)

private lemma integral_g_bounds :
    (0.279731 : ℝ) < ∫ t in (0 : ℝ)..3, g t ∧ ∫ t in (0 : ℝ)..3, g t ≤ 0.27973199 := by
  have hlo_dec : 41959700000000 < treeSum gLoTerm 8 0 151 := by decide
  have hhi_dec : treeSum gHiTerm 8 0 151 < 41959770000000 := by decide
  rw [treeSum_eq gLoTerm 8 0 151 (by norm_num)] at hlo_dec
  rw [treeSum_eq gHiTerm 8 0 151 (by norm_num)] at hhi_dec
  have hsum_lo : (41959700000000 : ℝ) / B <
      ∑ k ∈ range 151, (simpW 75 k : ℝ) * g ((k : ℝ) / 50) := by
    have hcast : (41959700000000 : ℝ) < ((∑ k ∈ range 151, gLoTerm (0 + k) : ℕ) : ℝ) := by
      exact_mod_cast hlo_dec
    have h1 : (41959700000000 : ℝ) / B < ((∑ k ∈ range 151, gLoTerm (0 + k) : ℕ) : ℝ) / B :=
      div_lt_div_of_pos_right hcast B_pos
    have h2 : ((∑ k ∈ range 151, gLoTerm (0 + k) : ℕ) : ℝ) / B ≤
        ∑ k ∈ range 151, (simpW 75 k : ℝ) * g ((k : ℝ) / 50) := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum
      intro k hk
      simpa only [zero_add] using gLoTerm_le k (Finset.mem_range.1 hk)
    exact lt_of_lt_of_le h1 h2
  have hsum_hi : ∑ k ∈ range 151, (simpW 75 k : ℝ) * g ((k : ℝ) / 50) <
      (41959770000000 : ℝ) / B := by
    have h1 : ∑ k ∈ range 151, (simpW 75 k : ℝ) * g ((k : ℝ) / 50) ≤
        ((∑ k ∈ range 151, gHiTerm (0 + k) : ℕ) : ℝ) / B := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum
      intro k _
      simpa only [zero_add] using le_gHiTerm k
    have hcast : ((∑ k ∈ range 151, gHiTerm (0 + k) : ℕ) : ℝ) < (41959770000000 : ℝ) := by
      exact_mod_cast hhi_dec
    have h2 : ((∑ k ∈ range 151, gHiTerm (0 + k) : ℕ) : ℝ) / B < (41959770000000 : ℝ) / B :=
      div_lt_div_of_pos_right hcast B_pos
    exact lt_of_le_of_lt h1 h2
  have hsimp := abs_le.1 composite_simpson_bound
  have hBval : (B : ℝ) = 10 ^ 12 := by norm_num [B]
  rw [hBval] at hsum_lo hsum_hi
  constructor <;> linarith

private lemma I_bounds : (0.279731 : ℝ) < I ∧ I ≤ 0.279732 := by
  obtain ⟨hlo, hhi⟩ := integral_g_bounds
  exact ⟨lt_of_lt_of_le hlo integral_g_le_I,
    le_trans I_le_integral_g_add_tail (by linarith)⟩

end Oeisa383652H2

theorem OMA.solution : OMA.R_oeis_a383652_R1.H2 := by
  obtain ⟨hlo, hhi⟩ := Oeisa383652H2.I_bounds
  exact ⟨1 - Oeisa383652H2.I, by linarith, by linarith, Oeisa383652H2.tendsto_riemann_sum⟩
