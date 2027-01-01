import OMAStatements.S_mo_301754_c2

open MeasureTheory Set intervalIntegral
open scoped ContDiff Interval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301754_c2.main) := by
  intro h
  have hf : ContDiffOn ℝ ∞ (fun x : ℝ => 3 * (x ^ 2)⁻¹ + 2) (Ioo 0 2) := by
    exact (contDiffOn_const.mul ((contDiffOn_id.pow 2).inv fun x hx =>
      pow_ne_zero 2 (ne_of_gt hx.1))).add contDiffOn_const
  obtain ⟨u, _, _, v, w, hv, _, hw, he⟩ :=
    h 0 2 (by norm_num) _ (fun _ => 1) (fun s => 1 + Real.sin s) hf
      contDiffOn_const (contDiff_const.add Real.contDiff_sin)
      ⟨2, fun s => by constructor <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s]⟩
  have bound : ∀ x ∈ Ioo (0 : ℝ) 1, x⁻¹ ≤ v x + (1 - v 1) := by
    intro x hx
    have hx2 : x ∈ Ioo (0 : ℝ) 2 := ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨hi, hi'⟩ := hw x hx2 1 (by constructor <;> norm_num) hx.2.le
    have hn : (0 : ℝ) ∉ [[x, 1]] := notMem_uIcc_of_lt hx.1 zero_lt_one
    have hle : (fun t : ℝ => t ^ (-2 : ℤ)) ≤ᵐ[volume.restrict (Icc x 1)] w := by
      have hs : Icc x 1 ⊆ Ioo (0 : ℝ) 2 := Icc_subset_Ioo hx.1 (by norm_num)
      filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with t ht
      change t ^ (-2 : ℤ) ≤ w t
      rw [zpow_neg, zpow_ofNat]
      have hc := mul_le_mul_of_nonneg_left
        (show 1 + Real.sin (u t) ≤ 2 by linarith [Real.sin_le_one (u t)])
        (le_max_left (0 : ℝ) (1 + w t))
      have hp : 0 ≤ (t ^ 2)⁻¹ := by positivity
      rcases max_choice (0 : ℝ) (1 + w t) with hm | hm <;>
        rw [hm] at ht hc <;> linarith
    have hm := integral_mono_ae_restrict hx.2.le
      (intervalIntegrable_zpow (Or.inr hn)) hi hle
    rw [integral_zpow (Or.inr ⟨by decide, hn⟩), ← hi'] at hm
    norm_num at hm
    linarith
  have hv' : IntegrableOn v (Ioo (0 : ℝ) 1) :=
    hv.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hc : IntegrableOn (fun _ : ℝ => 1 - v 1) (Ioo (0 : ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo (0 : ℝ) 1) := by
    apply (hv'.add hc).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le)]
    exact bound x hx
  have hr := (integrableOn_Ioo_rpow_iff (s := -1) zero_lt_one).mp
    (by simpa only [Real.rpow_neg_one] using hinv)
  exact lt_irrefl _ hr
