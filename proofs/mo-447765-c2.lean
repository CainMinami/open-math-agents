import OMAStatements.S_mo_447765_c2

open MeasureTheory ProbabilityTheory InformationTheory OMA.S_mo_447765_c2
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_447765_c2.main := by
  intro n c ε hc _hε hpos hfin
  have hcont : Continuous c := by
    simpa using hc.convexOn.continuousOn_interior
  let f : Space n → Space n → ℝ≥0∞ :=
    fun x y => (partition c ε)⁻¹ * weight c ε (y - x)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f weight
    fun_prop
  let q : Kernel (Space n) (Space n) :=
    ⟨fun x => volume.withDensity (f x), measurable_withDensity hf⟩
  have hq : IsMarkovKernel q := by
    constructor
    intro x
    constructor
    change volume.withDensity (f x) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold f
    rw [lintegral_const_mul _ (by unfold weight; fun_prop),
      lintegral_sub_right_eq_self (weight c ε) x]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have he : Measurable (ends (n := n)) := by
    apply Continuous.measurable
    unfold ends
    fun_prop
  refine ⟨q, hq, fun _ => rfl, ?_, ?_⟩
  · let line : Space n × Space n → Traj n := fun p =>
      ⟨fun t => (1 - (t : ℝ)) • p.1 + (t : ℝ) • p.2, by fun_prop⟩
    have hl : Measurable line := by
      apply Continuous.measurable
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : (Space n × Space n) × unitInterval =>
        (1 - (p.2 : ℝ)) • p.1.1 + (p.2 : ℝ) • p.1.2)
      fun_prop
    refine ⟨Kernel.deterministic line hl, inferInstance, ?_⟩
    apply Kernel.ext
    intro p
    rw [Kernel.map_apply _ he, Kernel.deterministic_apply, Measure.map_dirac' he,
      Kernel.id_apply]
    simp [ends, line]
  · intro μ ν _ _ K _ hK
    have project (π : Measure (Space n × Space n)) : (K ∘ₘ π).map ends = π := by
      rw [Measure.map_comp _ _ he, hK, Measure.id_comp]
    refine ⟨project _, le_antisymm ?_ ?_⟩
    · refine le_iInf fun π => le_iInf fun hπ => ?_
      have : IsProbabilityMeasure π := hπ.1
      refine iInf_le_of_le (K ∘ₘ π) (iInf_le_of_le (by infer_instance) ?_)
      refine iInf_le_of_le (by rw [project]; exact hπ) ?_
      exact mul_le_mul_right (klDiv_comp_right_le π (μ ⊗ₘ q) K) _
    · refine le_iInf fun P => le_iInf fun hP => le_iInf fun hp => ?_
      refine iInf_le_of_le (P.map ends) (iInf_le_of_le hp ?_)
      have h := klDiv_map_le P (K ∘ₘ (μ ⊗ₘ q)) he
      rw [project] at h
      exact mul_le_mul_right h _
