import OMAReductions.R_oeis_a215048_R1_H1_R1
import Mathlib

open Filter Topology MeasureTheory OMA.S_oeis_a215048

private theorem limiting_slope (f g : ℝ → ℝ) (c : ℝ)
    (hd : ∀ᶠ x in atTop, HasDerivAt f (g x) x)
    (hg : Tendsto g atTop (𝓝 c)) : Tendsto (fun x => f x / x) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hep : 0 < ε / 2 := half_pos he
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hd.and (Metric.tendsto_nhds.mp hg _ hep))
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop 0,
    eventually_gt_atTop ((f a - (c+ε/2)*a)/(ε/2)),
    eventually_gt_atTop (((c-ε/2)*a - f a)/(ε/2))] with x hx hx0 hup hlo
  have hc : ContinuousOn f (Set.Icc a x) := fun y hy =>
    (ha y hy.1).1.continuousAt.continuousWithinAt
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope f g hx hc
    (fun y hy => (ha y hy.1.le).1)
  have hy' := (ha y hy.1.le).2
  rw [Real.dist_eq,abs_lt,h] at hy'
  rw [Real.dist_eq,abs_lt]
  rw [div_lt_iff₀ hep] at hup hlo
  have hp := sub_pos.mpr hx
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hx0]
    have hl := (lt_div_iff₀ hp).mp (lt_sub_iff_add_lt.mp hy'.1)
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hx0]
    have hu := (div_lt_iff₀ hp).mp (sub_lt_iff_lt_add.mp hy'.2)
    linarith

theorem OMA.solution : OMA.R_oeis_a215048_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a215048_R1_H1_R1.H1
  have hd : ∀ᶠ x : ℝ in atTop, HasDerivAt li (Real.log x)⁻¹ x := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hc : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.uIcc 2 x) := by
      rw [Set.uIcc_of_le hx.le]
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact ((Real.continuousAt_log (by linarith : t ≠ 0)).inv₀
        (Real.log_pos ht1).ne').continuousWithinAt
    apply intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    · exact Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter
    · exact (Real.continuousAt_log (by linarith : x ≠ 0)).inv₀
        (Real.log_pos (by linarith)).ne'
  have ht := limiting_slope li (fun x => (Real.log x)⁻¹) 0 hd
    Real.tendsto_log_atTop.inv_tendsto_atTop
  apply limiting_slope _ (fun x => 1 + li x / x) 1
  · filter_upwards [hd, eventually_gt_atTop (2 : ℝ)] with x hx h
    have hlog := (Real.log_pos (show 1 < x by linarith)).ne'
    have hmul := hx.mul (Real.hasDerivAt_log (by linarith : x ≠ 0))
    simpa [hlog,div_eq_mul_inv,add_comm] using! hmul
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).add ht
