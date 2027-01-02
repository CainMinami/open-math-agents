import OMAStatements.S_mo_500570_c2
import Mathlib

open OMA.S_mo_500570_c2 MeasureTheory ProbabilityTheory
open scoped NNReal

namespace YWAux

instance (d : ℕ) : BorelSpace (Path d) := ⟨rfl⟩

instance (d : ℕ) : PolishSpace (Path d) := by
  let _ := UniformSpace.pseudoMetricSpace (Path d)
  let _ : MetricSpace (Path d) := MetricSpace.ofT0PseudoMetricSpace _
  infer_instance

lemma stop_cont (d : ℕ) : Continuous fun p : ℝ≥0 × Path d => stop p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (ℝ≥0 × Path d) × ℝ≥0 => q.1.2 (min q.2 q.1.1)
  fun_prop

lemma stop_meas {d : ℕ} {T : Path d → ℝ≥0} (hT : Measurable T) :
    Measurable fun x : Path d => stop (T x) x :=
  (stop_cont d).measurable.comp (hT.prodMk measurable_id)

/-- Agreement up to the smaller lifetime forces equal stopped paths. -/
lemma stop_eq {d : ℕ} {T : Path d → ℝ≥0} (hT : NonAnticipating T) {x y : Path d}
    (h : ∀ t : ℝ≥0, x (min t (min (T x) (T y))) = y (min t (min (T x) (T y)))) :
    stop (T x) x = stop (T y) y := by
  have hE : T x = T y := by
    rcases le_total (T x) (T y) with hl | hl
    · refine (hT x y fun t ht => ?_).symm
      have := h t
      rwa [min_eq_left hl, min_eq_left ht] at this
    · refine hT y x fun t ht => ?_
      have := h t
      rw [min_eq_right hl, min_eq_left ht] at this
      exact this.symm
  ext1 t
  have := h t
  rw [← hE, min_self] at this
  rw [← hE]
  exact this

end YWAux

open YWAux in
theorem OMA.solution : type_of% @OMA.S_mo_500570_c2.main := by
  intro m d ν _ Sols T hν hT hN hU μ hμ μ' hμ'
  have hs : Measurable fun p : Path m × Path d => (p.1, stop (T p.2) p.2) :=
    measurable_fst.prodMk ((stop_meas hT).comp measurable_snd)
  have prob : ∀ ρ ∈ Sols, IsProbabilityMeasure ρ := fun ρ hρ => by
    refine ⟨?_⟩
    rw [← Measure.fst_univ, hν ρ hρ, measure_univ]
  have h1 := prob μ hμ
  have h2 := prob μ' hμ'
  have e1 : ν ⊗ₘ μ.condKernel = μ := by rw [← hν μ hμ]; exact μ.disintegrate _
  have e2 : ν ⊗ₘ μ'.condKernel = μ' := by rw [← hν μ' hμ']; exact μ'.disintegrate _
  have hae := hU μ.condKernel μ'.condKernel (by rwa [e1]) (by rwa [e2])
  -- the two marginals of the coupling over the same `W`
  have m1 : (ν ⊗ₘ (μ.condKernel ×ₖ μ'.condKernel)).map (Prod.map id Prod.fst) = μ := by
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod, e1]
  have m2 : (ν ⊗ₘ (μ.condKernel ×ₖ μ'.condKernel)).map (Prod.map id Prod.snd) = μ' := by
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, e2]
  have key : μ.map (fun p => (p.1, stop (T p.2) p.2)) = μ'.map (fun p => (p.1, stop (T p.2) p.2)) := by
    conv_lhs => rw [← m1]
    conv_rhs => rw [← m2]
    rw [Measure.map_map hs (by fun_prop), Measure.map_map hs (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [hae] with p hp
    exact Prod.ext rfl (stop_eq hN hp)
  refine ⟨key, ?_⟩
  have := congrArg (Measure.map Prod.snd) key
  rwa [Measure.map_map measurable_snd hs, Measure.map_map measurable_snd hs] at this
