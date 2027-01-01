import OMAStatements.S_mo_472093_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_472093_c2

theorem OMA.solution : type_of% @OMA.S_mo_472093_c2.main := by
  intro d _ v K _ hloc hq
  obtain ⟨F, hF, hlaw⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨F, hF, fun x => ⟨hlaw x, ?_, ?_⟩⟩
  · intro t
    have hm : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
    have he : Measurable (fun p : PathSpace d => p t) :=
      (show Continuous (fun p : PathSpace d => p t) by fun_prop).measurable
    rw [← hlaw x, Measure.map_map he hm]
    rfl
  · have hm : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
    apply ae_of_ae_map hm.aemeasurable (p := Sol v x)
    rw [hlaw x]
    filter_upwards [hloc x, ae_all_iff.mpr (hq x)] with p hi hp
    let f : ℝ → E d := fun s => v (p s) s
    have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
      intervalIntegrable_iff.mpr <|
        (hi.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc
    have heq (t : ℝ) : p t = x + ∫ s in (0 : ℝ)..t, f s := by
      refine Rat.denseRange_cast.induction_on t ?_ hp
      exact isClosed_eq p.continuous
        (continuous_const.add (intervalIntegral.continuous_primitive hint 0))
    refine ⟨by simpa using heq 0, fun a b => ⟨hint a b, ?_⟩, ?_⟩
    · change p b = p a + ∫ s in a..b, f s
      rw [heq b, heq a, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)]
    · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (f := f) hi] with t ht
      change HasDerivAt (fun s => p s) (f t) t
      rw [show (fun s => p s) = (fun t => x + ∫ s in (0 : ℝ)..t, f s) from funext heq]
      exact (ht 0).const_add x
