import OMAStatements.S_mo_87204_c2
import Mathlib

namespace Y3_87204
open MeasureTheory OMA.S_mo_87204_c2 Set

lemma ba_le (X : Type) [TopologicalSpace X] : Ba X ≤ UMs X := fun S hS _ _ => ⟨S, hS, by simp⟩

/-- a probability measure on `UMs X` is determined by its Baire restriction -/
lemma eq_trim (X : Type) [TopologicalSpace X] (μ : @Measure X (UMs X)) (hμ : @IsProbabilityMeasure X (UMs X) μ)
    (S : Set X) (hS : MeasurableSet[UMs X] S) :
    ∃ T, MeasurableSet[Ba X] T ∧ (@Measure.trim X (Ba X) (UMs X) μ (ba_le X)) (symmDiff S T) = 0 ∧ μ S = μ T := by
  have hp : @IsProbabilityMeasure X (Ba X) (@Measure.trim X (Ba X) (UMs X) μ (ba_le X)) := by
    constructor
    rw [trim_measurableSet_eq (ba_le X) (@MeasurableSet.univ X (Ba X))]; exact hμ.measure_univ
  obtain ⟨T, hT, h0⟩ := hS _ hp
  refine ⟨T, hT, h0, ?_⟩
  have h1 : μ (symmDiff S T) = 0 := le_antisymm ((le_trim (ba_le X)).trans h0.le) bot_le
  exact measure_congr (measure_symmDiff_eq_zero_iff.1 h1)

lemma prob_trim (X : Type) [TopologicalSpace X] (μ : @Measure X (UMs X)) (hμ : @IsProbabilityMeasure X (UMs X) μ) :
    @IsProbabilityMeasure X (Ba X) (@Measure.trim X (Ba X) (UMs X) μ (ba_le X)) := by
  constructor
  rw [trim_measurableSet_eq (ba_le X) (@MeasurableSet.univ X (Ba X))]; exact hμ.measure_univ

lemma ums_le_null (X : Type) [TopologicalSpace X] (μ : @Measure X (Ba X)) (hμ : @IsProbabilityMeasure X (Ba X) μ) :
    UMs X ≤ @NullMeasurableSpace.instMeasurableSpace X (Ba X) μ := by
  intro S hS
  obtain ⟨T, hT, h0⟩ := hS μ hμ
  let _ := Ba X
  exact (hT.nullMeasurableSet (μ := μ)).congr (measure_symmDiff_eq_zero_iff.1 h0).symm

/-- extension of a Baire probability measure to the universally measurable sets -/
lemma exists_ext (X : Type) [TopologicalSpace X] (μ : @Measure X (Ba X)) (hμ : @IsProbabilityMeasure X (Ba X) μ) :
    ∃ ρ : @Measure X (UMs X), ∀ S, MeasurableSet[UMs X] S → ρ S = μ S := by
  let _ := Ba X
  refine ⟨@Measure.trim X (UMs X) _ μ.completion (ums_le_null X μ hμ), fun S hS => ?_⟩
  have := trim_measurableSet_eq (μ := μ.completion) (ums_le_null X μ hμ) hS
  exact this

lemma rect (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) (T : Set Y)
    (hS : MeasurableSet[UMs X] S) (hT : MeasurableSet[UMs Y] T) : MeasurableSet[UMs (X × Y)] (S ×ˢ T) := by
  intro π hπ
  let _ := Ba X
  let _ := Ba Y
  let _ := Ba (X × Y)
  have m1 : Measurable (Prod.fst : X × Y → X) := by
    refine measurable_generateFrom ?_
    rintro _ ⟨f, hf, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨fun p => f p.1, by fun_prop, rfl⟩
  have m2 : Measurable (Prod.snd : X × Y → Y) := by
    refine measurable_generateFrom ?_
    rintro _ ⟨f, hf, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨fun p => f p.2, by fun_prop, rfl⟩
  obtain ⟨A, hA, a0⟩ := hS (π.map Prod.fst) (Measure.isProbabilityMeasure_map m1.aemeasurable)
  obtain ⟨B, hB, b0⟩ := hT (π.map Prod.snd) (Measure.isProbabilityMeasure_map m2.aemeasurable)
  have a1 := Measure.preimage_null_of_map_null m1.aemeasurable a0
  have b1 := Measure.preimage_null_of_map_null m2.aemeasurable b0
  refine ⟨A ×ˢ B, (m1 hA).inter (m2 hB), measure_mono_null ?_ (measure_union_null a1 b1)⟩
  rintro ⟨x, y⟩ h
  simp only [mem_symmDiff, mem_prod, mem_union, mem_preimage] at h ⊢
  tauto

lemma star_of_eq (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (h : Ba (X × Y) = @Prod.instMeasurableSpace X Y (Ba X) (Ba Y)) : Star X Y := by
  intro μ ν hμ hν
  have pμ := prob_trim X μ hμ
  have pν := prob_trim Y ν hν
  set μ' := @Measure.trim X (Ba X) (UMs X) μ (ba_le X) with hμ'
  set ν' := @Measure.trim Y (Ba Y) (UMs Y) ν (ba_le Y) with hν'
  have key : ∃ π : @Measure (X × Y) (Ba (X × Y)), @IsProbabilityMeasure _ (Ba (X × Y)) π ∧
      (∀ S T, π (S ×ˢ T) = μ' S * ν' T) ∧
      ∀ π' : @Measure (X × Y) (Ba (X × Y)), @IsProbabilityMeasure _ (Ba (X × Y)) π' →
        (∀ S T, MeasurableSet[Ba X] S → MeasurableSet[Ba Y] T → π' (S ×ˢ T) = μ' S * ν' T) → π' = π := by
    rw [h]
    let _ := Ba X
    let _ := Ba Y
    refine ⟨μ'.prod ν', inferInstance, fun S T => Measure.prod_prod S T, fun π' _ h' => ?_⟩
    exact (Measure.prod_eq h').symm
  obtain ⟨π, hπ, hr, hu⟩ := key
  obtain ⟨ρ, hρ⟩ := exists_ext (X × Y) π hπ
  have rect : ∀ S T, MeasurableSet[UMs X] S → MeasurableSet[UMs Y] T → MeasurableSet[UMs (X × Y)] (S ×ˢ T) := by
    exact fun S T hS hT => rect X Y S T hS hT
  refine ⟨ρ, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [hρ _ (@MeasurableSet.univ _ (UMs (X × Y)))]; exact hπ.measure_univ
  · intro S T hS hT
    obtain ⟨A, hA, a0, a1⟩ := eq_trim X μ hμ S hS
    obtain ⟨B, hB, b0, b1⟩ := eq_trim Y ν hν T hT
    rw [hρ _ (rect S T hS hT), hr, a1, b1, measure_congr (measure_symmDiff_eq_zero_iff.1 a0),
      measure_congr (measure_symmDiff_eq_zero_iff.1 b0), trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hB]
  · rintro ρ' ⟨hp', h'⟩
    have e : @Measure.trim _ (Ba (X × Y)) (UMs (X × Y)) ρ' (ba_le _) = π := by
      refine hu _ (prob_trim _ ρ' hp') fun S T hS hT => ?_
      have hST : MeasurableSet[Ba (X × Y)] (S ×ˢ T) := by
        rw [h]; exact @MeasurableSet.prod X Y (Ba X) (Ba Y) S T hS hT
      rw [trim_measurableSet_eq _ hST, h' S T (ba_le X _ hS) (ba_le Y _ hT),
        trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hT]
    refine @Measure.ext _ (UMs (X × Y)) _ _ fun S hS => ?_
    obtain ⟨A, hA, a0, a1⟩ := eq_trim _ ρ' hp' S hS
    rw [e] at a0
    rw [hρ S hS, a1, measure_congr (measure_symmDiff_eq_zero_iff.1 a0), ← e, trim_measurableSet_eq _ hA]

lemma cont_meas (X : Type) [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f) : @Measurable X ℝ (Ba X) _ f := by
  let _ := Ba X
  refine measurable_of_isClosed fun C hC => ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine MeasurableSpace.measurableSet_generateFrom ⟨fun x => Metric.infDist (f x) C, by fun_prop, ?_⟩
    ext x
    simp [hC.mem_iff_infDist_zero hne]

lemma prod_le (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    @Prod.instMeasurableSpace X Y (Ba X) (Ba Y) ≤ Ba (X × Y) := by
  refine sup_le ?_ ?_
  · rw [MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨f, hf, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨fun p => f p.1, by fun_prop, rfl⟩
  · rw [MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨f, hf, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨fun p => f p.2, by fun_prop, rfl⟩

lemma compact_eq (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] : Ba (X × Y) = @Prod.instMeasurableSpace X Y (Ba X) (Ba Y) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (prod_le X Y)
  let _ := Ba X
  let _ := Ba Y
  let A : Subalgebra ℝ C(X × Y, ℝ) :=
    { carrier := {f | Measurable f}
      mul_mem' := fun {a b} ha hb => Measurable.mul (f := a) (g := b) ha hb
      add_mem' := fun {a b} ha hb => Measurable.add (f := a) (g := b) ha hb
      algebraMap_mem' := fun r => (measurable_const : Measurable fun _ : X × Y => r) }
  have sep : A.SeparatesPoints := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · have hy : y ≠ y' := fun h => hne (by rw [hx, h])
      obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := y))
        (isClosed_singleton (x := y')) (by simpa using hy)
      refine ⟨_, ⟨f.comp ⟨Prod.snd, continuous_snd⟩, (cont_meas Y f f.continuous).comp measurable_snd, rfl⟩, ?_⟩
      have a := h0 (mem_singleton y); have b := h1 (mem_singleton y')
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [a, b]; simp
    · obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x))
        (isClosed_singleton (x := x')) (by simpa using hx)
      refine ⟨_, ⟨f.comp ⟨Prod.fst, continuous_fst⟩, (cont_meas X f f.continuous).comp measurable_fst, rfl⟩, ?_⟩
      have a := h0 (mem_singleton x); have b := h1 (mem_singleton x')
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [a, b]; simp
  have top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  rintro _ ⟨f, hf, rfl⟩
  have hmem : (⟨f, hf⟩ : C(X × Y, ℝ)) ∈ closure (A : Set C(X × Y, ℝ)) := by
    have : (⟨f, hf⟩ : C(X × Y, ℝ)) ∈ A.topologicalClosure := by rw [top]; trivial
    exact this
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  have hm : Measurable f := by
    refine measurable_of_tendsto_metrizable (f := fun n => (u n : X × Y → ℝ)) (fun n => hu n) ?_
    rw [tendsto_pi_nhds]
    intro p
    exact ((continuous_eval_const (F := C(X × Y, ℝ)) p).tendsto _).comp hlim
  exact hm (measurableSet_singleton (0 : ℝ))

lemma ba_borel (X : Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] : Ba X = borel X := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨f, hf, rfl⟩
    let _ := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    exact (isClosed_eq hf continuous_const).measurableSet
  · rw [borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.generateFrom_le fun C hC => ?_
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact @MeasurableSet.empty X (Ba X)
    · refine MeasurableSpace.measurableSet_generateFrom ⟨fun x => Metric.infDist x C, by fun_prop, ?_⟩
      ext x
      simp [hC.mem_iff_infDist_zero hne]

lemma metr_eq (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology X] :
    Ba (X × Y) = @Prod.instMeasurableSpace X Y (Ba X) (Ba Y) := by
  rw [ba_borel, ba_borel, ba_borel]
  let _ := borel X
  let _ := borel Y
  haveI : BorelSpace X := ⟨rfl⟩
  haveI : BorelSpace Y := ⟨rfl⟩
  exact (Prod.borelSpace (α := X) (β := Y)).measurable_eq.symm

end Y3_87204

theorem OMA.solution : type_of% @OMA.S_mo_87204_c2.main :=
  ⟨fun X Y _ _ _ _ h => Y3_87204.star_of_eq X Y h,
   fun X Y _ _ _ _ _ _ => Y3_87204.star_of_eq X Y (Y3_87204.compact_eq X Y),
   fun X Y _ _ _ _ _ => Y3_87204.star_of_eq X Y (Y3_87204.metr_eq X Y)⟩
