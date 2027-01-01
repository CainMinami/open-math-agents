import OMAStatements.S_mo_112102_c2

open MeasureTheory Set ProbabilityTheory OMA.S_mo_112102_c2
open scoped ENNReal

namespace SparsePaths

abbrev Path := ℝ → ℝ
abbrev Sample := {x : Path // (Function.support x).Countable}

private abbrev small : MeasurableSpace Path where
  MeasurableSet' A := ∃ S : Set ℝ, S.Countable ∧
    ∀ x y : Path, EqOn x y S → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨∅, countable_empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro A ⟨S, hS, h⟩
    exact ⟨S, hS, fun x y e => not_congr (h x y e)⟩
  measurableSet_iUnion := by
    intro f hf
    choose S hS h using hf
    refine ⟨⋃ i, S i, countable_iUnion hS, fun x y e => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => h i x y (e.mono (subset_iUnion S i))

private theorem small_le : (inferInstance : MeasurableSpace Path) ≤ small := by
  unfold Path MeasurableSpace.pi
  apply iSup_le
  rintro i _ ⟨B, _, rfl⟩
  refine ⟨{i}, countable_singleton i, fun x y e => ?_⟩
  change x i ∈ B ↔ y i ∈ B
  rw [e (mem_singleton i)]

private theorem uniqueTrace {A B : Set Path} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (e : (Subtype.val : Sample → Path) ⁻¹' A = Subtype.val ⁻¹' B) : A = B := by
  obtain ⟨S, hs, h⟩ := small_le _ ha
  obtain ⟨T, ht, k⟩ := small_le _ hb
  ext x
  let y : Sample := ⟨(S ∪ T).indicator x, (hs.union ht).mono support_indicator_subset⟩
  have hy : EqOn x y.val (S ∪ T) := fun i hi => (indicator_of_mem hi x).symm
  rw [h x y.val (hy.mono subset_union_left), k x y.val (hy.mono subset_union_right)]
  exact Set.ext_iff.mp e y

private theorem liftLaw (ν : Measure Path) :
    ∃ μ : Measure Sample, μ.map Subtype.val = ν := by
  classical
  have rep : ∀ A : Set Sample, MeasurableSet A →
      ∃ B : Set Path, MeasurableSet B ∧ Subtype.val ⁻¹' B = A := fun _ h => h
  choose R mR eR using rep
  have eqR (A : Set Sample) (h : MeasurableSet A) (B : Set Path) (hb : MeasurableSet B)
      (he : Subtype.val ⁻¹' B = A) : R A h = B :=
    uniqueTrace (mR A h) hb ((eR A h).trans he.symm)
  let m := fun A h => ν (R A h)
  have m0 : m ∅ MeasurableSet.empty = 0 := by
    unfold m
    rw [eqR ∅ MeasurableSet.empty ∅ MeasurableSet.empty rfl, measure_empty]
  have mU : ∀ ⦃f : ℕ → Set Sample⦄ (h : ∀ i, MeasurableSet (f i)),
      Pairwise (fun i j => Disjoint (f i) (f j)) →
      m (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, m (f i) (h i) := by
    intro f h hd
    unfold m
    rw [eqR _ _ (⋃ i, R (f i) (h i)) (.iUnion fun i => mR _ _) (by simp [preimage_iUnion, eR])]
    apply measure_iUnion _ (fun i => mR _ _)
    intro i j hij
    apply disjoint_iff_inter_eq_empty.mpr
    apply uniqueTrace ((mR _ _).inter (mR _ _)) MeasurableSet.empty
    rw [preimage_inter, eR, eR, preimage_empty]
    exact disjoint_iff_inter_eq_empty.mp (hd hij)
  refine ⟨Measure.ofMeasurable m m0 mU, ?_⟩
  ext B hb
  rw [Measure.map_apply measurable_subtype_coe hb,
    Measure.ofMeasurable_apply _ (measurable_subtype_coe hb)]
  exact congrArg ν (eqR _ _ B hb rfl)

private noncomputable def X (t : ℝ) (ω : Sample) : ℝ := if t = 0 then 0 else ω.val t

private theorem mx (t : ℝ) : Measurable (X t) := by
  unfold X
  by_cases ht : t = 0
  · simp [ht, measurable_const]
  · simp only [if_neg ht]
    exact (measurable_pi_apply t).comp measurable_subtype_coe

private theorem vanishes (ω : Sample) :
    (fun t => X t ω) =ᵐ[volume.restrict (Icc 0 1)] (fun _ => (0 : ℝ)) := by
  apply ae_restrict_of_ae
  apply ae_iff.mpr
  apply measure_mono_null _ (ω.property.measure_zero volume)
  intro t ht
  change ¬ X t ω = 0 at ht
  by_cases e : t = 0
  · simp [X, e] at ht
  · simpa [X, e, Function.mem_support] using ht

private theorem zeroArea : area 1 X = fun _ => 0 := by
  funext ω
  unfold area
  rw [integral_congr_ae (vanishes ω), integral_zero]

private theorem historyIndep (μ : Measure Sample) [IsProbabilityMeasure μ]
    (hi : iIndepFun X μ) {a b : ℝ} (hab : a < b)
    (A : Set Sample) (hA : MeasurableSet[history X a] A)
    (B : Set ℝ) (hB : MeasurableSet B) :
    μ (A ∩ X b ⁻¹' B) = μ A * μ (X b ⁻¹' B) := by
  have hd : Disjoint (Icc 0 a) ({b} : Set ℝ) := by
    rw [disjoint_singleton_right]
    exact fun h => hab.not_ge h.2
  have hi' := indep_iSup_of_disjoint (fun i => (mx i).comap_le) hi.iIndep hd
  simp only [iSup_singleton] at hi'
  exact (Indep_iff _ _ _).mp hi' _ _ hA ⟨B, hB, rfl⟩


private noncomputable def d : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1

private theorem noDensity : ¬ (type_of% @OMA.S_mo_112102_c2.main) := by
  intro H
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hd : volume.withDensity d = ν := withDensity_indicator_one measurableSet_Icc
  obtain ⟨μ, hμ⟩ := liftLaw (Measure.infinitePi (fun _ : ℝ => ν))
  have : IsProbabilityMeasure (μ.map Subtype.val) := by rw [hμ]; infer_instance
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map Subtype.val
  let Y := fun t : ℝ => fun ω : Sample => ω.val t
  have my : ∀ t, Measurable (Y t) :=
    fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  have law (t : ℝ) : μ.map (Y t) = ν := by
    change μ.map ((fun x : Path => x t) ∘ Subtype.val) = ν
    rw [← Measure.map_map (measurable_pi_apply t) measurable_subtype_coe, hμ,
      Measure.infinitePi_map_eval]
  have iy : iIndepFun Y μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map my]
    simp_rw [law]
    exact hμ
  have ix : iIndepFun X μ := by
    exact iy.comp (fun (t : ℝ) (x : ℝ) => if t = 0 then 0 else x)
      (by intro i; by_cases e : i = 0 <;> simp only [e, ↓reduceIte] <;> fun_prop)
  let f := fun _ _ _ : ℝ => d
  have hm : MarkovDensity μ 1 X f := by
    intro a b ha hab _hb
    refine ⟨?_, ?_, ?_⟩
    · have md : Measurable d := measurable_const.indicator measurableSet_Icc
      exact md.comp measurable_snd
    · intro x
      change (∫⁻ y, d y) = 1
      simpa [hd] using (withDensity_apply (μ := volume) d MeasurableSet.univ).symm
    · intro A hA B hB
      have eb : X b = Y b := by
        funext ω
        exact if_neg (ha.trans_lt hab).ne'
      have hB' : μ (X b ⁻¹' B) = ∫⁻ y in B, d y := by
        rw [← Measure.map_apply (mx b) hB, eb, law, ← hd, withDensity_apply _ hB]
      rw [historyIndep μ ix hab A hA B hB, hB']
      simp [f, lintegral_const, mul_comm]
  obtain ⟨g, _, hg⟩ := H 1 0 zero_lt_one f
  have h := hg Sample μ X (by simp [X]) (fun t _ => mx t) hm
    (Filter.Eventually.of_forall fun ω => (integrable_const (0 : ℝ)).congr (vanishes ω).symm)
    (by rw [zeroArea]; exact measurable_const)
  have z : μ.map (area 1 X) {0} = 0 := by
    rw [h]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  rw [zeroArea, Measure.map_apply measurable_const (measurableSet_singleton _)] at z
  simp at z

end SparsePaths

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112102_c2.main) :=
  SparsePaths.noDensity
