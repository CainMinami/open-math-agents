import OMAStatements.S_mo_463338_c2

open Set MeasureTheory unitInterval Filter Topology ProbabilityTheory
open OMA.S_mo_463338_c2

/- Specialization of the inverse CDF argument in Mathlib's
Probability.Kernel.Representation to a single law on the unit interval. -/
private theorem quantLaw (ν : Measure I) [IsProbabilityMeasure ν] :
    Measurable (quant ν) ∧ volume.map (quant ν) = ν := by
  have mono : Monotone (quant ν) := by
    intro u w huw
    exact sSup_le_sSup fun x hx => lt_of_lt_of_le hx (show u.val ≤ w.val from huw)
  refine ⟨mono.measurable, Measure.ext_of_Iic _ _ fun x => ?_⟩
  have hi : Iic x = Icc 0 x := by ext; simp
  have hb : ν.real (Icc 0 x) ∈ I := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [Measure.map_apply mono.measurable measurableSet_Iic, hi,
    ← ofReal_measureReal (measure_ne_top ν _), ← volume_Iic ⟨_, hb⟩]
  congr 1
  ext u
  change quant ν u ∈ Icc 0 x ↔ u.val ≤ ν.real (Icc 0 x)
  conv => lhs; rw [← hi, mem_Iic]
  constructor
  · intro hu
    by_cases hx : x = 1
    · simp [hx, ← univ_eq_Icc, u.2.2]
    let F := fun y : I => ν.real (Icc 0 y)
    have : NeBot (𝓝[>] x) :=
      nhdsGT_neBot_of_exists_gt ⟨1, lt_of_le_of_ne x.2.2 hx⟩
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] x) (g := F) continuousWithinAt_const ?_ ?_
    · have hc := continuousWithinAt_Ioi_iff_Ici.mpr
        ((cdf (ν.map Subtype.val)).right_continuous x)
      simp_rw [F, ← unitInterval.cdf_eq_real ν]
      exact hc.comp (Continuous.continuousWithinAt (by fun_prop)) (fun y hy => hy)
    · refine eventually_nhdsWithin_of_forall fun y hy => le_of_not_gt fun h => ?_
      exact (not_le_of_gt hy) ((le_sSup (s := {z : I | ν.real (Icc 0 z) < u.val}) h).trans hu)
  · intro hu
    apply sSup_le
    intro y hy
    by_contra! h
    exact (not_lt_of_ge (hu.trans (measureReal_mono (Icc_subset_Icc_right h.le)))) hy

private theorem geometry {n d : ℕ} (v : Fin n → Fin d → ℝ) (hv : ∀ i, ‖v i‖ = 1) :
    MeasurableSet (body v) ∧ (interior (body v)).Nonempty := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Space v :=
    { toFun := fun c => ∑ i, c i • gen v i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have hc : Convex ℝ (body v) :=
    (convex_closedBall (0 : Space v) 1).inter ((convex_Ici (0 : Fin n → ℝ)).linear_image L)
  constructor
  · have hs : IsSigmaCompact (Ici (0 : Fin n → ℝ)) :=
      isSigmaCompact_univ.of_isClosed_subset isClosed_Ici (subset_univ _)
    obtain ⟨A, ha, he⟩ := hs.image L.continuous_of_finiteDimensional
    apply Metric.isClosed_closedBall.measurableSet.inter
    rw [show (fun c : Fin n → ℝ => ∑ i, c i • gen v i) = ⇑L from rfl, ← he]
    exact MeasurableSet.iUnion fun i => (ha i).measurableSet
  · have hz : (0 : Space v) ∈ body v :=
      ⟨by simp, 0, mem_Ici.mpr le_rfl, L.map_zero⟩
    have hg : range (gen v) ⊆ body v := by
      rintro _ ⟨i, rfl⟩
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (hv i).le
      · refine ⟨fun j => if i = j then 1 else 0, fun j => ?_, ?_⟩
        · simp; split <;> simp
        · simp [ite_smul]
    have ht : Submodule.span ℝ (range (gen v)) = ⊤ := by
      apply Submodule.map_injective_of_injective (Space v).injective_subtype
      rw [Submodule.map_subtype_top, Submodule.map_span, ← range_comp]
      rfl
    apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
    have hspan : Submodule.span ℝ (body v) = ⊤ :=
      top_unique (ht ▸ Submodule.span_mono hg : ⊤ ≤ Submodule.span ℝ (body v))
    have he := affineSpan_insert_zero (k := ℝ) (body v)
    rw [insert_eq_of_mem hz, hspan] at he
    exact SetLike.coe_injective he

theorem OMA.solution : type_of% @OMA.S_mo_463338_c2.main := by
  intro n d v hv K μ P
  obtain ⟨hm, hi⟩ := geometry v hv
  have hp : 0 < μ K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos μ hi) (measure_mono interior_subset)
  have hf : μ K < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left)
      (isCompact_closedBall (0 : Space v) 1).measure_lt_top
  have hP : IsProbabilityMeasure P := by
    constructor
    dsimp only [P]
    rw [Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply hm, image_univ,
      Subtype.range_coe]
    exact ENNReal.inv_mul_cancel hp.ne' hf.ne
  have : Nonempty K := (nonempty_of_measure_ne_zero hp.ne').coe_sort
  have : StandardBorelSpace K := hm.standardBorel
  let e := sigmoid ∘ embeddingReal K
  have he : MeasurableEmbedding e := measurableEmbedding_sigmoid_comp_embeddingReal K
  have : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  obtain ⟨hq, hqmap⟩ := quantLaw (P.map e)
  have hs := he.measurable_invFun.comp hq
  have law : volume.map (he.invFun ∘ quant (P.map e)) = P := by
    rw [← Measure.map_map he.measurable_invFun hq, hqmap,
      Measure.map_map he.measurable_invFun he.measurable,
      he.leftInverse_invFun.id, Measure.map_id]
  refine ⟨hm, hp, hf, hP, e, he.invFun, he.measurable, he.measurable_invFun,
    he.leftInverse_invFun, hs, law, ?_⟩
  change volume.map (Subtype.val ∘ (he.invFun ∘ quant (P.map e))) = _
  rw [← Measure.map_map measurable_subtype_coe hs, law]
  exact (Measure.map_smul _ _ _).trans (congrArg ((μ K)⁻¹ • ·) (map_comap_subtype_coe hm μ))
