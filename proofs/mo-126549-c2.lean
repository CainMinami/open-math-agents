import OMAStatements.S_mo_126549_c2
open MeasureTheory Set Filter OMA.S_mo_126549_c2
open scoped Topology ContDiff

private theorem affineLaw (f : ℝ → ℝ) {e : ℝ} (he : 0 < e)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ x in (fun x : ℝ => 4 + e * x) ⁻¹' S, f x) =
    ∫ y in S, f ((y - 4) / e) / e := by
  let g := S.indicator (fun y => f ((y - 4) / e) / e)
  rw [← integral_indicator (hS.preimage (by fun_prop)), ← integral_indicator hS]
  change _ = ∫ y, g y
  rw [← integral_add_left_eq_self g (4 : ℝ)]
  have h := Measure.integral_comp_mul_left (fun t => g (4 + t)) e
  rw [abs_of_pos (inv_pos.mpr he), smul_eq_mul] at h
  apply mul_left_cancel₀ (inv_ne_zero he.ne')
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hm : 4 + e * x ∈ S
  · rw [indicator_of_mem (show x ∈ (fun t : ℝ => 4 + e * t) ⁻¹' S from hm)]
    unfold g
    rw [indicator_of_mem hm, add_sub_cancel_left, mul_div_cancel_left₀ _ he.ne',
      div_eq_mul_inv, mul_comm]
  · rw [indicator_of_notMem (show x ∉ (fun t : ℝ => 4 + e * t) ⁻¹' S from hm)]
    unfold g
    rw [indicator_of_notMem hm, mul_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126549_c2.main) := by
  intro H
  let b : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let f := b.normed volume
  let P : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hf : ∀ x, 0 ≤ f x := b.nonneg_normed
  have hfM : Measurable f := b.continuous_normed.measurable
  have law (S : Set ℝ) (hs : MeasurableSet S) : P.real S = ∫ x in S, f x := by
    rw [measureReal_def, show P = volume.withDensity (fun x => ENNReal.ofReal (f x)) from rfl, withDensity_apply _ hs,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) hfM.aestronglyMeasurable]
  have : IsProbabilityMeasure P := by
    constructor
    change volume.withDensity _ univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (Eventually.of_forall hf),
      b.integral_normed, ENNReal.ofReal_one]
  have hx : ∀ᵐ x ∂P, 1 < x ∧ x < 3 := by
    refine (ae_withDensity_iff hfM.ennreal_ofReal).mpr (Eventually.of_forall fun x h => ?_)
    have hs : x ∈ Function.support f := fun hz => h (by simp [hz])
    rw [show f = b.normed volume from rfl, b.support_normed_eq, Metric.mem_ball,
      Real.dist_eq, abs_lt] at hs
    change - (1 : ℝ) < x - 2 ∧ x - 2 < 1 at hs
    constructor <;> linarith
  obtain ⟨B, hB, hu⟩ := H 8 4 (by norm_num) (by norm_num) f
  obtain ⟨e, he, he1, hsmall, hbound⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0).and ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
      ((hB.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and hu))).exists
  change 0 < e at he
  let Y := fun x : ℝ => 4 + e * x
  let g := fun y : ℝ => f ((y - 4) / e) / e
  have hX : SmoothPDF P id f := ⟨measurable_id, b.contDiff_normed, hf, law⟩
  have hY : SmoothPDF P Y g := by
    refine ⟨by unfold Y; fun_prop, ?_, fun y => div_nonneg (hf _) he.le, ?_⟩
    · exact (b.contDiff_normed.comp (contDiff_id.sub contDiff_const |>.div_const e)).div_const e
    · intro S hs
      exact (law _ (hs.preimage (show Measurable Y by unfold Y; fun_prop))).trans
        (affineLaw f he S hs)
  have hb := hbound P id Y g hX hY (by
    filter_upwards [hx] with x h
    simp only [id, Y]
    refine ⟨by linarith, by nlinarith, by nlinarith⟩)
  have hall : P (Y ⁻¹' Icc 4 (4 * (1 + e))) = 1 := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_Icc.preimage hY.1)).mp
    show ∀ᵐ x ∂P, Y x ∈ Icc 4 (4 * (1 + e))
    filter_upwards [hx] with x h
    change 4 ≤ 4 + e * x ∧ 4 + e * x ≤ 4 * (1 + e)
    constructor <;> nlinarith
  rw [← hY.2.2.2 _ measurableSet_Icc, measureReal_def, hall, ENNReal.toReal_one] at hb
  exact (not_le_of_gt hsmall) hb
