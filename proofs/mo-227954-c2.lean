import OMAStatements.S_mo_227954_c2

open MeasureTheory Set Filter Topology TopologicalSpace OMA.S_mo_227954_c2

private theorem denseInf {X : Type} [TopologicalSpace X] {d : ℕ → X}
    (hd : DenseRange d) {f : X → ℝ} (hf : Continuous f) :
    (⨅ i, f (d i)) = ⨅ x, f x := by
  rw [← Dense.ciInf' (S := range d) hd hf]
  apply congrArg sInf
  ext y
  simp only [mem_range, Subtype.exists]
  grind

private theorem upperMono {μ : Measure ℝ} {f g : ℝ → ℝ} (h : f ≤ᵐ[μ] g) :
    upperIntegral μ f ≤ upperIntegral μ g := by
  unfold upperIntegral
  refine le_iInf fun k => ?_
  exact iInf_le_of_le ⟨k.val, k.property.1, h.trans k.property.2⟩ le_rfl

private theorem shiftLimit {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) :
    Tendsto (fun e : ℝ => ∫ t, f t + e ∂μ) (𝓝[>] 0) (𝓝 (∫ t, f t ∂μ)) := by
  simp_rw [integral_add hf (integrable_const _), integral_const, smul_eq_mul]
  simpa using (tendsto_const_nhds (x := ∫ t, f t ∂μ) |>.add
    (tendsto_const_nhds (x := μ.real univ) |>.mul (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0))))

theorem OMA.solution : type_of% @OMA.S_mo_227954_c2.main := by
  classical
  intro n U hU hK a b _hab g μ C m cost hm hc
  let : Nonempty U := hU.to_subtype
  let : CompactSpace U := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let d := denseSeq U
  let F := fun i => (hm (d i)).mk (fun t => g t (d i))
  have hF : ∀ i, Measurable (F i) := fun i => (hm (d i)).measurable_mk
  have heq : ∀ᵐ t ∂μ, ∀ i, g t (d i) = F i t :=
    ae_all_iff.mpr fun i => (hm (d i)).ae_eq_mk
  let M := fun t => ⨅ i, F i t
  have hM : Measurable M := Measurable.iInf hF
  have hmM : m =ᵐ[μ] M := by
    filter_upwards [hc, heq] with t ht et
    dsimp [m, M]
    simp_rw [← et]
    exact (denseInf (denseRange_denseSeq U) ht).symm
  have lower (u : C) : m ≤ᵐ[μ] cost u := by
    filter_upwards [hc] with t ht
    exact ciInf_le (isCompact_range ht).bddBelow (u.val t)
  have approx (e : ℝ) (he : 0 < e) : ∃ u : C, cost u ≤ᵐ[μ] fun t => m t + e := by
    let A := fun i => {t | F i t < M t + e}
    have hA : ∀ i, MeasurableSet (A i) :=
      fun i => measurableSet_lt (hF i) (hM.add measurable_const)
    let P := fun t i => t ∈ A i ∨ t ∉ ⋃ j, A j
    have hp : ∀ t, ∃ i, P t i := by
      intro t
      by_cases h : t ∈ ⋃ j, A j
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact ⟨i, Or.inl hi⟩
      · exact ⟨0, Or.inr h⟩
    have hi := measurable_find (p := P) hp fun i =>
      (hA i).union (MeasurableSet.iUnion hA).compl
    refine ⟨⟨fun t => d (Nat.find (hp t)), (measurable_of_countable d).comp hi⟩, ?_⟩
    filter_upwards [heq, hmM] with t ht hmt
    change g t (d (Nat.find (hp t))) ≤ m t + e
    rw [ht, hmt]
    have h : t ∈ ⋃ j, A j := mem_iUnion.mpr
      (exists_lt_of_ciInf_lt (f := fun i => F i t) (lt_add_of_pos_right (M t) he))
    exact le_of_lt ((Nat.find_spec (hp t)).resolve_right (not_not.mpr h))
  constructor
  · refine le_antisymm ?_ (le_iInf fun u => upperMono (lower u))
    unfold upperIntegral
    refine le_iInf fun k => ?_
    apply ge_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (shiftLimit k.property.1))
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨u, hu⟩ := approx e he
    refine iInf_le_of_le u (iInf_le_of_le ⟨fun t => k.val t + e,
      k.property.1.add (integrable_const e), ?_⟩ le_rfl)
    exact hu.trans (k.property.2.mono fun t ht => add_le_add_left ht e)
  · intro hall
    obtain ⟨u, hu⟩ := approx 1 one_pos
    have hmi : Integrable m μ := by
      refine integrable_of_le_of_le (hM.aemeasurable.congr hmM.symm).aestronglyMeasurable
        ?_ (lower u) ((hall u).sub (integrable_const (1 : ℝ))) (hall u)
      exact hu.mono fun t ht => sub_le_iff_le_add.mpr ht
    let : Nonempty C := ⟨u⟩
    refine ⟨hmi, ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
      (fun v => integral_mono_ae hmi (hall v) (lower v)) ?_⟩
    intro w hw
    obtain ⟨e, he, hew⟩ := ((eventually_mem_nhdsWithin).and
      ((shiftLimit hmi).eventually (gt_mem_nhds hw))).exists
    obtain ⟨v, hv⟩ := approx e he
    exact ⟨v, lt_of_le_of_lt (integral_mono_ae (hall v)
      (hmi.add (integrable_const e)) hv) hew⟩
