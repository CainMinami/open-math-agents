import OMAStatements.S_arxiv_2101_01296_c2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_arxiv_2101_01296_c2
open Filter MeasureTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01296_c2.main := by
  intro u u1 u2 hu
  have hmass : 8 * Real.pi < mass u := by
    by_contra! hm
    let f : ℝ → ℝ := fun s => s ^ 2 * u s ^ 2
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    have hf : Integrable f μ := hu.finite_mass
    have hm' : ∫ s, f s ∂μ ≤ 2 := by
      change 4 * Real.pi * (∫ s, f s ∂μ) ≤ 8 * Real.pi at hm
      exact le_of_mul_le_mul_left (by simpa only [mul_comm 2, ← mul_assoc] using
        (show (4 * Real.pi) * (∫ s, f s ∂μ) ≤ (4 * Real.pi) * 2 by linarith)) (by positivity)
    have hp (r : ℝ) (hr : 0 < r) : potential u r < 2 / r := by
      let g : ℝ → ℝ := fun s => f s / max r s
      have hgmeas : AEStronglyMeasurable g μ :=
        by
          have hk : Measurable (fun s : ℝ => (max r s)⁻¹) :=
            (measurable_const.max measurable_id).inv
          have hg' : AEStronglyMeasurable (fun s => f s * (max r s)⁻¹) μ :=
            hf.aestronglyMeasurable.mul hk.aestronglyMeasurable
          simpa only [g, div_eq_mul_inv] using hg'
      have hle (s : ℝ) : g s ≤ f s / r :=
        div_le_div_of_nonneg_left (by dsimp [f]; positivity) hr (le_max_left _ _)
      have hg0 (s : ℝ) : 0 ≤ g s :=
        div_nonneg (by dsimp [f]; positivity) (hr.le.trans (le_max_left _ _))
      have hg : Integrable g μ := (hf.div_const r).mono' hgmeas
        (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s)]; exact hle s)
      have hd (s : ℝ) (hs : r < s) : 0 < f s / r - g s := by
        have hs' := hr.trans hs
        have hsu := hu.pos s hs'
        have hfs : 0 < f s := by dsimp [f]; positivity
        exact sub_pos.mpr (div_lt_div_of_pos_left hfs hr (hs.trans_le (le_max_right _ _)))
      have hi : 0 < ∫ s, (f s / r - g s) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun s => sub_nonneg.mpr (hle s)) ((hf.div_const r).sub hg)]
        have hsub : Ioi r ⊆ Function.support (fun s => f s / r - g s) :=
          fun s hs => (hd s hs).ne'
        have hμ : 0 < μ (Ioi r) := by
          dsimp [μ]
          rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hr.le),
            Real.volume_Ioi]
          exact ENNReal.zero_lt_top
        exact hμ.trans_le (measure_mono hsub)
      rw [integral_sub (hf.div_const r) hg, integral_div] at hi
      exact (sub_pos.mp hi).trans_le (div_le_div_of_nonneg_right hm' hr.le)
    let W : ℝ → ℝ := fun r => (r ^ 2 * Real.exp (-r)) * (u1 r + u r)
    have hW (r : ℝ) (hr : 0 < r) :
        HasDerivAt W (r ^ 2 * Real.exp (-r) * ((2 / r - potential u r) * u r)) r := by
      have h := (((hasDerivAt_id r).pow 2).mul
        ((hasDerivAt_id r).neg.exp)).mul ((hu.deriv_two r hr).add (hu.deriv_one r hr))
      convert h using 1 <;> try rfl
      change r ^ 2 * Real.exp (-r) * ((2 / r - potential u r) * u r) =
        (2 * r ^ (2 - 1 : ℕ) * 1 * Real.exp (-r) +
          r ^ 2 * (Real.exp (-r) * -1)) * (u1 r + u r) +
        r ^ 2 * Real.exp (-r) * (u2 r + u1 r)
      have he := hu.equation r hr
      have he' : r * u2 r + 2 * u1 r = r * (u r - potential u r * u r) := by
        field_simp [hr.ne'] at he
        linear_combination -he
      field_simp [hr.ne']
      linear_combination -r * he'
    have hmono : StrictMonoOn W (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      · intro r hr
        exact (hW r hr).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ioi] at hr
        rw [(hW r hr).deriv]
        exact mul_pos (mul_pos (pow_pos (show 0 < r from hr) _) (Real.exp_pos _))
          (mul_pos (sub_pos.mpr (hp r hr)) (hu.pos r hr))
    obtain ⟨B, hB⟩ := hu.bounded
    have hbound (r : ℝ) (hr : 0 < r) : ‖W r‖ ≤ (r ^ 2 * Real.exp (-r)) * (B + B) := by
      unfold W
      rw [norm_mul, Real.norm_eq_abs (r ^ 2 * Real.exp (-r)), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (hB r hr).2 (hB r hr).1)) (by positivity)
    have hzero : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero_norm'
      · filter_upwards [self_mem_nhdsWithin] with r hr using hbound r hr
      · have h : Continuous (fun r : ℝ => (r ^ 2 * Real.exp (-r)) * (B + B)) :=
          ((continuous_id.pow 2).mul (Real.continuous_exp.comp continuous_id.neg)).mul
            continuous_const
        simpa using h.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt.tendsto
    have hinfty : Tendsto W atTop (𝓝 0) := by
      apply squeeze_zero_norm'
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using hbound r hr
      · simpa using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).mul_const (B + B)
    have hw0 : 0 ≤ W 1 := by
      apply le_of_tendsto hzero
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
      exact (hmono hr (by norm_num : (1 : ℝ) ∈ Ioi 0) hr').le
    have hw2 : W 2 ≤ 0 := by
      apply ge_of_tendsto hinfty
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
      exact (hmono (by norm_num : (2 : ℝ) ∈ Ioi 0) (by linarith : 0 < r) hr).le
    exact (not_lt_of_ge (hw2.trans hw0))
      (hmono (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num))
  refine ⟨hmass, ?_⟩
  intro A hA
  let p := mass u / (8 * Real.pi) - 1
  have hp : 0 < p := sub_pos.mpr ((lt_div_iff₀ (by positivity)).2 (by simpa using hmass))
  have he (r : ℝ) (hr : 0 < r) : A / r ^ (1 - mass u / (8 * Real.pi)) = A * r ^ p := by
    rw [show 1 - mass u / (8 * Real.pi) = -p by dsimp [p]; ring,
      Real.rpow_neg hr.le, div_inv_eq_mul]
  constructor
  · intro r hr s hs hrs
    dsimp only
    rw [he r hr, he s hs]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr.le hrs hp) hA
  · refine ((tendsto_rpow_atTop hp).const_mul_atTop hA).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using (he r hr).symm
