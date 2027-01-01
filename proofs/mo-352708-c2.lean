import OMAStatements.S_mo_352708_c2

open CompactlySupported CompactlySupportedContinuousMap MeasureTheory TopologicalSpace RealRMK

theorem OMA.solution : type_of% @OMA.S_mo_352708_c2.main := by
  intro X m s
  have ht : ∃ _t : TopologicalSpace X, T2Space X ∧ LocallyCompactSpace X ∧
      BorelSpace X ∧ SecondCountableTopology X := by
    by_cases hc : Countable X
    · let : TopologicalSpace X := ⊥
      let : DiscreteTopology X := ⟨rfl⟩
      exact ⟨‹TopologicalSpace X›, inferInstance, inferInstance, inferInstance, inferInstance⟩
    · let e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hc not_countable
      let := e.toEquiv.topologicalSpace
      let f : X ≃ₜ ℝ := e.toEquiv.homeomorph
      exact ⟨‹TopologicalSpace X›, f.symm.t2Space, f.isOpenEmbedding.locallyCompactSpace,
        e.measurableEmbedding.borelSpace ⟨rfl⟩, f.secondCountableTopology⟩
  obtain ⟨t, h, l, b, c⟩ := ht
  refine ⟨t, h, l, b, c, ?_⟩
  intro μ hμ
  have hr : μ.Regular := inferInstance
  refine ⟨integralPositiveLinearMap μ, rieszMeasure_integralPositiveLinearMap, ?_⟩
  intro Λ hΛ
  subst μ
  exact (integralPositiveLinearMap_rieszMeasure Λ).symm
