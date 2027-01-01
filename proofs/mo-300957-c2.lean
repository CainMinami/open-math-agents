import OMAStatements.S_mo_300957_c2
open MeasureTheory Filter Topology OMA.S_mo_300957_c2
open scoped BoundedContinuousFunction ENNReal NNReal

namespace RandomLaw
variable {S : Type} [MetricSpace S] [TopologicalSpace.SeparableSpace S]
  [MeasurableSpace S] [BorelSpace S]

private theorem finiteApprox (μ : ProbabilityMeasure S) :
    ∃ u : ℕ → ProbabilityMeasure S, Tendsto u atTop (𝓝 μ) ∧
      ∀ n, ∃ s : Finset S, (u n : Measure S) (s : Set S)ᶜ = 0 := by
  classical
  have hi : StronglyMeasurable (id : S → S) := measurable_id.stronglyMeasurable
  let a := hi.approx
  let u := fun n => μ.map (a n).measurable.aemeasurable
  refine ⟨u, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_, ?_⟩
  · intro f
    simp only [u, ProbabilityMeasure.toMeasure_map,
      integral_map (a _).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (a n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm (a n x))
      (ae_of_all _ fun x => (f.continuous.tendsto x).comp (hi.tendsto_approx x))
  · intro n
    refine ⟨(a n).range, ?_⟩
    rw [show (u n : Measure S) = (μ : Measure S).map (a n) from
      ProbabilityMeasure.toMeasure_map _ _, Measure.map_apply (a n).measurable
        (Finset.measurableSet _).compl]
    have he : (a n) ⁻¹' ((a n).range : Set S)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx ((a n).mem_range_self x)
    rw [he, measure_empty]

variable {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Ω → S → S)
  (hF : Measurable (Function.uncurry F)) (Φ : ProbabilityMeasure S → ProbabilityMeasure S)
  (law : ∀ μ, (Φ μ : Measure S) =
      ((P : Measure Ω).prod (μ : Measure S)).map (Function.uncurry F))

include hF law in
private theorem lawIntegral (f : S →ᵇ ℝ) (μ : ProbabilityMeasure S) :
    ∫ y, f y ∂(Φ μ : Measure S) =
      ∫ x, ∫ ω, f (F ω x) ∂(P : Measure Ω) ∂(μ : Measure S) := by
  rw [law, integral_map hF.aemeasurable f.continuous.aestronglyMeasurable]
  exact integral_prod_symm _ (Integrable.of_bound
    (f.continuous.measurable.comp hF).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z => f.norm_coe_le_norm _))

include hF law in
private theorem feller :
    Continuous Φ ↔ ∀ f : S →ᵇ ℝ,
      Continuous fun x => ∫ ω, f (F ω x) ∂(P : Measure Ω) := by
  have avg := lawIntegral P F hF Φ law
  constructor
  · intro h f
    have hc := (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h f).comp
      (continuous_diracProba (X := S))
    change Continuous (fun x => ∫ y, f y ∂(Φ (diracProba x) : Measure S)) at hc
    simp_rw [avg f] at hc
    simpa only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac] using hc
  · intro h
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    let g : S → ℝ := fun x => ∫ ω, f (F ω x) ∂(P : Measure Ω)
    have b (x : S) : ‖g x‖ ≤ ‖f‖ := by
      simpa [g] using norm_integral_le_of_norm_le_const
        (μ := (P : Measure Ω)) (f := fun ω => f (F ω x))
        (ae_of_all _ fun ω => f.norm_coe_le_norm (F ω x))
    let G : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, h f⟩ (‖f‖ + ‖f‖)
      (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (b x) (b y)))
    simp_rw [avg]
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction G

include hF law in
private theorem hit_eq (μ : ProbabilityMeasure S) (s : Finset S)
    (hs : (μ : Measure S) (s : Set S)ᶜ = 0) (A : Set S) (hA : MeasurableSet A) :
    hit P F μ s A = (Φ μ : Measure S) A := by
  have hr : (μ : Measure S).restrict (s : Set S) = (μ : Measure S) :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
  rw [law, Measure.map_apply hF hA, Measure.prod_apply_symm (hF hA),
    hit, ← lintegral_finset, hr]
  rfl
end RandomLaw

open RandomLaw

theorem OMA.solution : type_of% @OMA.S_mo_300957_c2.main := by
  intro S Ω _ _ _ _ _ _ P F hF Φ law
  have hf := feller P F hF Φ law
  have hitLaw := hit_eq P F hF Φ law
  let H : ProbabilityMeasure S ≃ₜ LevyProkhorov (ProbabilityMeasure S) :=
    LevyProkhorov.probabilityMeasureHomeomorph
  have nonneg (μ ν : ProbabilityMeasure S) : 0 ≤ rho μ ν :=
    dist_nonneg (x := H μ) (y := H ν)
  refine ⟨hf, ?_⟩
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro μ ν s t hs ht ε A hε hA
    have hp := lt_of_le_of_lt (mul_nonneg c.coe_nonneg (nonneg μ ν)) hε
    have hd : levyProkhorovEDist (Φ μ : Measure S) (Φ ν : Measure S) <
        ENNReal.ofReal ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr
        ((h μ ν).trans_lt hε)
    rw [hitLaw μ s hs A hA, hitLaw ν t ht _ Metric.isOpen_thickening.measurableSet]
    simpa only [ENNReal.toReal_ofReal hp.le] using
      left_measure_le_of_levyProkhorovEDist_lt hd hA
  · rintro ⟨c, hc, test⟩
    have finiteLaw (μ ν : ProbabilityMeasure S) (s t : Finset S)
        (hs : (μ : Measure S) (s : Set S)ᶜ = 0)
        (ht : (ν : Measure S) (t : Set S)ᶜ = 0) :
        rho (Φ μ) (Φ ν) ≤ c * rho μ ν := by
      apply levyProkhorovDist_le_of_forall_le _ _ (mul_nonneg c.coe_nonneg (nonneg μ ν))
      intro ε A hε hA
      rw [← hitLaw μ s hs A hA, ← hitLaw ν t ht _ Metric.isOpen_thickening.measurableSet]
      exact test μ ν s t hs ht ε A hε hA
    -- The single-atom tests already imply continuity of the transition law.
    have atom (x : S) : (diracProba x : Measure S) (({x} : Finset S) : Set S)ᶜ = 0 := by
      simp [Set.indicator]
    have hD : Continuous (fun x : S => Φ (diracProba x)) := by
      let D := fun x : S => H (diracProba x)
      let T := fun x : S => H (Φ (diracProba x))
      have hd : Continuous D := H.continuous.comp continuous_diracProba
      have hT : Continuous T := by
        apply continuous_iff_continuousAt.mpr
        intro x
        apply tendsto_iff_dist_tendsto_zero.mpr
        have z : Tendsto (fun y => (c : ℝ) * dist (D y) (D x)) (𝓝 x) (𝓝 0) := by
          simpa using ((hd.tendsto x).dist (tendsto_const_nhds (x := D x))).const_mul (c : ℝ)
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun y => finiteLaw _ _ _ _ (atom y) (atom x)) z
      exact H.symm.continuous.comp hT
    have hΦ : Continuous Φ := by
      apply hf.mpr
      intro f
      have h := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hD f
      simp_rw [lawIntegral P F hF Φ law f] at h
      simpa only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac] using h
    refine ⟨c, hc, ?_⟩
    intro μ ν
    obtain ⟨u, hu, su⟩ := finiteApprox μ
    obtain ⟨v, hv, sv⟩ := finiteApprox ν
    apply le_of_tendsto_of_tendsto
      ((H.continuous.continuousAt.tendsto.comp (hΦ.continuousAt.tendsto.comp hu)).dist
        (H.continuous.continuousAt.tendsto.comp (hΦ.continuousAt.tendsto.comp hv)))
      (((H.continuous.continuousAt.tendsto.comp hu).dist
        (H.continuous.continuousAt.tendsto.comp hv)).const_mul (c : ℝ))
    exact Eventually.of_forall fun n =>
      finiteLaw _ _ _ _ (su n).choose_spec (sv n).choose_spec
