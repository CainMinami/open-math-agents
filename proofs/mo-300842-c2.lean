import OMAStatements.S_mo_300842_c2

open MeasureTheory Filter Finset OMA.S_mo_300842_c2
open scoped ENNReal Topology

private noncomputable def unitLaw (a : ℕ → ℝ) (i : ℕ) : Measure ℝ :=
  volume.restrict (Set.Icc (a i) (a i + 1))

private instance (a : ℕ → ℝ) (i : ℕ) : IsProbabilityMeasure (unitLaw a i) := by
  constructor
  simp [unitLaw, Real.volume_Icc]

private theorem marginal (a : ℕ → ℝ) (I : Finset ℕ) :
    (Measure.infinitePi (unitLaw a)).map I.restrict = boxLaw a I := by
  rw [Measure.infinitePi_map_restrict, boxLaw, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_300842_c2.main := by
  intro a b
  let μ := (1 / 2 : ℝ≥0∞) • (Measure.infinitePi (unitLaw a) + Measure.infinitePi (unitLaw b))
  have hp : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_div, one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  have hm (I : Finset ℕ) : μ.map I.restrict = weighted a b I := by
    unfold μ weighted
    rw [Measure.map_smul, Measure.map_add _ _ (measurable_restrict I), marginal, marginal]
  refine ⟨μ, hp, fun I => ⟨?_, hm I⟩, ?_⟩
  · rw [← hm I]
    exact Measure.isProbabilityMeasure_map (measurable_restrict I).aemeasurable
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  have hc (I : Finset ℕ) : Continuous (pad I) := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ I
    · simp only [pad, dif_pos h]
      exact continuous_apply _
    · simp only [pad, dif_neg h]
      exact continuous_const
  have eq (I : Finset ℕ) : (∫ x, f (pad I x) ∂weighted a b I) =
      ∫ x, f (pad I (I.restrict x)) ∂μ := by
    rw [← hm I]
    exact integral_map (measurable_restrict I).aemeasurable
      (hf.comp (hc I)).aestronglyMeasurable
  simp_rw [eq]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact ((hf.comp (hc _)).measurable.comp (measurable_restrict _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun _ => hC _
  · refine ae_of_all _ fun x => hf.continuousAt.tendsto.comp ?_
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [pad, hn]
