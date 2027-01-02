import OMAStatements.S_mo_360554_c2
open MeasureTheory OMA.S_mo_360554_c2

private theorem reduceWindow (T τ : ℝ) (n k : ℕ) :
    {x | window T τ n k x} = hits T τ n k := by
  ext x
  simp only [Set.mem_ofPred_eq, hits, Set.mem_iUnion, window]
  constructor
  · rintro ⟨t, ht, hT, hc⟩
    let s := Finset.univ.filter (fun j : Index k => start τ x j ≤ t)
    have hn : none ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s (start τ x) ⟨_, hn⟩
    have hjt := (Finset.mem_filter.mp hj).2
    refine ⟨j, hm _ hn, by linarith, ?_⟩
    rw [← hc]
    congr 1
    apply Finset.filter_congr
    intro i _
    have a : x i ≤ t → x i ≤ start τ x j :=
      fun h => hm (some (i,false)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have b : x i - τ ≤ t → x i - τ ≤ start τ x j :=
      fun h => hm (some (i,true)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨lt_of_not_ge fun h => (not_le.mpr h₁) (a h), by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨lt_of_le_of_lt hjt h₁, sub_le_iff_le_add.mp (b (sub_le_iff_le_add.mpr h₂))⟩
  · rintro ⟨j,h⟩
    exact ⟨_,h⟩

private theorem measurableHits (T τ : ℝ) (n k : ℕ) : MeasurableSet (hits T τ n k) := by
  apply MeasurableSet.iUnion
  intro j
  have hj : Measurable (fun x : Fin k → ℝ => start τ x j) := by
    rcases j with _ | ⟨i, _ | _⟩
    · exact measurable_const
    · exact measurable_pi_apply _
    · exact (measurable_pi_apply _).sub measurable_const
  have he := hj.add (measurable_const (a := τ))
  refine (measurableSet_le measurable_const hj).inter ((measurableSet_le he measurable_const).inter ?_)
  let p := fun (x : Fin k → ℝ) i => start τ x j < x i ∧ x i ≤ start τ x j + τ
  have hm : Measurable (fun x => ∑ i : Fin k, if p x i then (1 : ℕ) else 0) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite ((measurableSet_lt hj (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) he)) measurable_const measurable_const
  simp only [Finset.sum_boole, Nat.cast_id] at hm
  exact hm (measurableSet_singleton n)

private theorem integralEq (T : ℝ) (k : ℕ) (f : (Fin k → ℝ) → ENNReal)
    (hf : Measurable f) :
    (∫⁻ x, f x ∂sampleLaw T k) = integrateTimes T k f := by
  have : IsFiniteMeasure (timeLaw T) := by
    constructor
    rw [timeLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  induction k with
  | zero =>
    rw [sampleLaw, Measure.pi_of_empty _ (fun _ => 0), lintegral_dirac, integrateTimes]
  | succ k ih =>
    have hp : MeasurePreserving (insertTime k)
        ((timeLaw T).prod (sampleLaw T k)) (sampleLaw T (k+1)) :=
      MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove
        (fun _ : Fin (k+1) => timeLaw T) 0)
    have : IsFiniteMeasure (sampleLaw T k) := by unfold sampleLaw; infer_instance
    rw [← hp.lintegral_comp hf, lintegral_prod (fun z => f (insertTime k z)) (hf.comp hp.measurable).aemeasurable,
      integrateTimes]
    apply lintegral_congr
    intro u
    exact ih _ (hf.comp (hp.measurable.comp (measurable_const.prodMk measurable_id)))

theorem OMA.solution : type_of% @OMA.S_mo_360554_c2.main := by
  intro r T τ n _ _
  have hs : MeasurableSet (scanEvent T τ n) := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet {x | window T τ n k x}
    rw [reduceWindow]
    exact measurableHits _ _ _ _
  rw [scanMeasure, Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  have hm : Measurable (fun x : Fin k → ℝ => (⟨k,x⟩ : Config)) :=
    fun _ h => MeasurableSpace.measurableSet_iInf.mp h k
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hs]
  congr 1
  change sampleLaw T k {x | window T τ n k x} = _
  rw [reduceWindow, ← lintegral_indicator_one (measurableHits T τ n k)]
  exact integralEq _ _ _ (measurable_const.indicator (measurableHits _ _ _ _))
