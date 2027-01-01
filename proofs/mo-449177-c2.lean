import OMAStatements.S_mo_449177_c2
import Mathlib

namespace P449177
open OMA.S_mo_449177_c2 MeasureTheory Filter Topology TopologicalSpace

variable (X : Type) [TopologicalSpace X] [MeasurableSpace X]

/-- finite unions of basic open sets -/
def fam [SecondCountableTopology X] : Set (Set X) :=
  (fun T : Finset (Set X) => ⋃ t ∈ T, t) '' {T | ∀ t ∈ T, t ∈ countableBasis X}

/-- countable subbasis -/
def sub [SecondCountableTopology X] : Set (Set (ProbabilityMeasure X)) :=
  (fun p : Set X × ℚ => {μ : ProbabilityMeasure X | ((Real.toNNReal p.2 : NNReal) : ENNReal) < (μ : Measure X) p.1}) ''
    (fam X ×ˢ Set.univ)

lemma fam_countable [SecondCountableTopology X] : (fam X).Countable := by
  apply Set.Countable.image
  have := Set.countable_ofPred_finite_subset (countable_countableBasis X)
  refine (this.preimage_of_injOn (f := fun T : Finset (Set X) => (T : Set (Set X)))
    (fun a _ b _ h => Finset.coe_injective h)).mono ?_
  intro T hT
  exact ⟨T.finite_toSet, fun t ht => hT t ht⟩

lemma sub_countable [SecondCountableTopology X] : (sub X).Countable :=
  ((fam_countable X).prod Set.countable_univ).image _

lemma fam_open [SecondCountableTopology X] {V : Set X} (hV : V ∈ fam X) : IsOpen V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact isOpen_biUnion fun t ht => isOpen_of_mem_countableBasis (hT t ht)

lemma weak_le [MetrizableSpace X] [BorelSpace X] :
    (inferInstance : TopologicalSpace (ProbabilityMeasure X)) ≤ openSetTopology X := by
  letI := metrizableSpaceMetric X
  apply le_generateFrom
  rintro _ ⟨U, a, hU, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro μ hμ
  have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id) (L := 𝓝 μ) tendsto_id hU
  exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hμ this)

lemma open_le [SecondCountableTopology X] : openSetTopology X ≤ generateFrom (sub X) := by
  apply generateFrom_anti
  rintro _ ⟨⟨V, q⟩, ⟨hV, _⟩, rfl⟩
  exact ⟨V, _, fam_open X hV, rfl⟩

lemma sub_le [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] :
    generateFrom (sub X) ≤ (inferInstance : TopologicalSpace (ProbabilityMeasure X)) := by
  letI := metrizableSpaceMetric X
  rw [le_iff_nhds]
  intro μ
  have hsc : @SecondCountableTopology _ (generateFrom (sub X)) :=
    @SecondCountableTopology.mk _ (generateFrom (sub X)) ⟨sub X, sub_countable X, rfl⟩
  have hcg : (@nhds _ (generateFrom (sub X)) μ).IsCountablyGenerated :=
    @FirstCountableTopology.nhds_generated_countable _ (generateFrom (sub X)) inferInstance μ
  have key : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X)
      (@nhds _ (generateFrom (sub X)) μ) (𝓝 μ) := by
    apply tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hd
    have hq3 : (Real.toNNReal q) < μ G := by
      rw [← ENNReal.coe_lt_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact hq2
    obtain ⟨T, hT, hr, hsub⟩ := ProbabilityMeasure.exists_lt_measure_biUnion_of_isOpen (S := countableBasis X) μ
      (fun u hu x hx => by
        obtain ⟨v, hv, h1, h2⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hu
        exact ⟨v, hv, (isOpen_of_mem_countableBasis hv).mem_nhds h1, h2⟩) hG hq3
    have hmem : {ν : ProbabilityMeasure X | ((Real.toNNReal q : NNReal) : ENNReal) < (ν : Measure X) (⋃ t ∈ T, t)} ∈
        @nhds _ (generateFrom (sub X)) μ := by
      refine @IsOpen.mem_nhds _ (generateFrom (sub X)) _ _
        (isOpen_generateFrom_of_mem ⟨(⋃ t ∈ T, t, q), ⟨⟨T, hT, rfl⟩, trivial⟩, rfl⟩) ?_
      change ((Real.toNNReal q : NNReal) : ENNReal) < (μ : Measure X) (⋃ t ∈ T, t)
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact ENNReal.coe_lt_coe.2 hr
    refine lt_of_lt_of_le hcd (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hmem] with ν hν
    exact (hq1.le.trans hν.le).trans (measure_mono hsub)
  exact key

end P449177

open P449177 MeasureTheory TopologicalSpace OMA.S_mo_449177_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_449177_c2.main := by
  intro X _ _ _ _ _
  letI := metrizableSpaceMetric X
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have e1 := le_antisymm (weak_le X) ((open_le X).trans (sub_le X))
  have e2 := le_antisymm ((weak_le X).trans (open_le X)) (sub_le X)
  have hsc : SecondCountableTopology (ProbabilityMeasure X) := ⟨sub X, sub_countable X, e2⟩
  have hev : ∀ s : Set X, MeasurableSet s →
      Measurable[evaluationAlgebra X] (fun μ : ProbabilityMeasure X => (μ : Measure X) s) := by
    intro s hs
    exact measurable_iff_comap_le.2 (le_iSup (fun s : {s : Set X // MeasurableSet s} =>
      MeasurableSpace.comap (fun μ : ProbabilityMeasure X => (μ : Measure X) s.1) inferInstance) ⟨s, hs⟩)
  have e3 : borel (ProbabilityMeasure X) = evaluationAlgebra X := by
    apply le_antisymm
    · rw [borel_eq_generateFrom_of_subbasis e2]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨⟨V, q⟩, ⟨hV, _⟩, rfl⟩
      exact hev V (fam_open X hV).measurableSet measurableSet_Ioi
    · apply iSup_le
      rintro ⟨s, hs⟩
      rw [← measurable_iff_comap_le]
      letI : MeasurableSpace (ProbabilityMeasure X) := borel _
      have : Measurable (fun μ : ProbabilityMeasure X => (μ : Measure X)) := by
        refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
          (S := {U : Set X | IsOpen U}) (BorelSpace.measurable_eq) isPiSystem_isOpen ?_
        intro U hU
        refine measurable_of_Ioi fun a => ?_
        apply MeasurableSpace.measurableSet_generateFrom
        exact weak_le X _ (isOpen_generateFrom_of_mem ⟨U, a, hU, rfl⟩)
      exact (Measure.measurable_coe hs).comp this
  refine ⟨e1, hsc, e3, ?_⟩
  intro Ω _ ξ
  rw [e3]
  constructor
  · intro h s hs
    exact (hev s hs).comp h
  · intro h
    rw [measurable_iff_comap_le, evaluationAlgebra, MeasurableSpace.comap_iSup]
    apply iSup_le
    rintro ⟨s, hs⟩
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.1 (h s hs)
