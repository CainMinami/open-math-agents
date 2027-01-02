import OMAReductions.R_SkewesNumber_skewes_crossover_known_bounds_R1_H1_R1
import Mathlib

/-
# Proof of `SkewesNumber.skewes_crossover_known_bounds.R1.H1.R1.H1`

Proves the strict endpoint inequality `π(2) < li(2)` (i.e. `1 < Real.logIntegral 2`) using
rational Padé bounds for `log (1 ± u)` on `(0, 1)`:
- `log (1 + u) < u (6 + u) / (6 + 4u)` (derivative difference `4u³ / ((6 + 4u)²(1 + u)) > 0`),
- `-log (1 - u) > u (6 - u) / (6 - 4u)` (derivative difference `4u³ / ((6 - 4u)²(1 - u)) > 0`),

yielding the pointwise lower bound
`1 / log (1 + u) + 1 / log (1 - u) > 36 / (36 - u²) ≥ 1 + u² / 36` on `(0, 1)`,
and hence `li(2) ≥ 1 + 1 / 108 > 1 = π(2)`.
-/

namespace SkewesEndpointProof

private lemma log_one_add_lt_pade {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u) < u * (6 + u) / (6 + 4 * u) := by
  let g : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt g (4 * t ^ 3 / ((6 + 4 * t) ^ 2 * (1 + t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1 : 1 + t ≠ 0 := by linarith
    have h6 : 6 + 4 * t ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => x * (6 + x)) (6 + 2 * t) t :=
      ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (6 : ℝ)).fun_add (hasDerivAt_id' t))).congr_deriv
        (by ring)
    have hden : HasDerivAt (fun x : ℝ => 6 + 4 * x) 4 t :=
      ((hasDerivAt_const t (6 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul 4)).congr_deriv
        (by ring)
    have hquot := hnum.fun_div hden h6
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1).congr_deriv
        (by ring)
    exact (hquot.fun_sub hlog).congr_deriv (by field_simp [h1, h6]; ring)
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h6 : 6 + 4 * t ≠ 0 := by linarith [ht.1]
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_id.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) h6).sub
      ((Real.continuousAt_log h1).comp (continuousAt_const.add continuousAt_id))
  have hmono : StrictMonoOn g (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := ht.1
    positivity
  have h0u : g 0 < g u := hmono (by simp [hu.le]) (by simp [hu.le]) hu
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma pade_lt_neg_log_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * (6 - u) / (6 - 4 * u) < -Real.log (1 - u) := by
  let h : ℝ → ℝ := fun t => -Real.log (1 - t) - t * (6 - t) / (6 - 4 * t)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt h (4 * t ^ 3 / ((6 - 4 * t) ^ 2 * (1 - t))) t := by
    intro t ht
    have ht1 : t < 1 := lt_trans ht.2 hu1
    have h1 : 1 - t ≠ 0 := by linarith
    have h6 : 6 - 4 * t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 / (1 - t)) t :=
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log h1).fun_neg).congr_deriv
        (by field_simp [h1]; ring)
    have hnum : HasDerivAt (fun x : ℝ => x * (6 - x)) (6 - 2 * t) t :=
      ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (6 : ℝ)).fun_sub (hasDerivAt_id' t))).congr_deriv
        (by ring)
    have hden : HasDerivAt (fun x : ℝ => 6 - 4 * x) (-4) t :=
      ((hasDerivAt_const t (6 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 4)).congr_deriv
        (by ring)
    have hquot := hnum.fun_div hden h6
    exact (hlog.fun_sub hquot).congr_deriv (by
      rw [div_sub_div _ _ h1 (pow_ne_zero 2 h6)]
      congr 1 <;> ring)
  have hcont : ContinuousOn h (Set.Icc 0 u) := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1 : 1 - t ≠ 0 := by linarith
    have h6 : 6 - 4 * t ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    exact (((Real.continuousAt_log h1).comp (continuousAt_const.sub continuousAt_id)).neg).sub
      ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) h6)
  have hmono : StrictMonoOn h (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h6 : 0 < 6 - 4 * t := by linarith [ht.2]
    positivity
  have h0u : h 0 < h u := hmono (by simp [hu0.le]) (by simp [hu0.le]) hu0
  have hh0 : h 0 = 0 := by simp [h]
  linarith

private lemma integrand_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    1 + u ^ 2 / 36 ≤ 1 / Real.log (1 + u) + 1 / Real.log (1 - u) := by
  have hlp : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hlm : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hb1 : (6 + 4 * u) / (u * (6 + u)) < 1 / Real.log (1 + u) := by
    have h := log_one_add_lt_pade hu0
    have hd : 0 < u * (6 + u) := by positivity
    have h6 : 0 < 6 + 4 * u := by linarith
    rw [div_lt_div_iff₀ hd hlp, one_mul]
    rw [lt_div_iff₀ h6] at h
    linarith
  have hb2 : 1 / (-Real.log (1 - u)) < (6 - 4 * u) / (u * (6 - u)) := by
    have h := pade_lt_neg_log_one_sub hu0 hu1
    have hd : 0 < u * (6 - u) := by nlinarith
    have h6 : 0 < 6 - 4 * u := by linarith
    rw [div_lt_div_iff₀ hlm hd, one_mul]
    rw [div_lt_iff₀ h6] at h
    linarith
  have hdiff : (6 + 4 * u) / (u * (6 + u)) - (6 - 4 * u) / (u * (6 - u)) =
      36 / (36 - u ^ 2) := by
    have hu : u ≠ 0 := hu0.ne'
    have h6p : 6 + u ≠ 0 := by linarith
    have h6m : 6 - u ≠ 0 := by linarith
    have h36 : 36 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [hu, h6p, h6m, h36]
    ring
  have hquad : 1 + u ^ 2 / 36 ≤ 36 / (36 - u ^ 2) := by
    have h36 : 0 < 36 - u ^ 2 := by nlinarith
    rw [le_div_iff₀ h36]
    nlinarith
  have hneg : 1 / Real.log (1 - u) = -(1 / (-Real.log (1 - u))) := by
    rw [div_neg, neg_neg]
  linarith

private lemma one_lt_logIntegralTwo : (1 : ℝ) < Real.logIntegralTwo := by
  rw [Real.logIntegralTwo]
  have hint_lo : MeasureTheory.IntegrableOn (fun u : ℝ => 1 + u ^ 2 / 36) (Set.Ioo 0 1) := by
    have hc : Continuous (fun u : ℝ => (1 : ℝ) + u ^ 2 / 36) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hle :
      ∫ u in Set.Ioo (0 : ℝ) 1, (1 + u ^ 2 / 36) ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u)) :=
    MeasureTheory.setIntegral_mono_on hint_lo Real.logIntegralTwo_integrand_integrableOn
      measurableSet_Ioo fun u ⟨hu0, hu1⟩ => integrand_ge hu0 hu1
  have hval : ∫ u in Set.Ioo (0 : ℝ) 1, (1 + u ^ 2 / 36) = 1 + 1 / 108 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun u : ℝ => u ^ 2 / 36) MeasureTheory.volume 0 1 :=
      ((continuous_pow 2).div_const 36).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_pow]
    norm_num
  linarith

end SkewesEndpointProof

theorem OMA.solution :
    OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hpi : Nat.primeCounting 2 = 1 := by decide
  rw [hpi, Nat.cast_one, Nat.cast_ofNat, Real.logIntegral_two]
  exact SkewesEndpointProof.one_lt_logIntegralTwo
