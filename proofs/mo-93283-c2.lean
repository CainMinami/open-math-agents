import OMAStatements.S_mo_93283_c2
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_93283_c2
open scoped NNReal Topology BoundedContinuousFunction

private lemma clock_norm {T : ℝ≥0} (a : PathSpace T) : clock a = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [clock]

theorem OMA.solution : type_of% @OMA.S_mo_93283_c2.main := by
  intro Ω m F T P _ Z _ had _ α X s hα hX hIto ν _
  have hd (n : ℕ) : Measurable ((s n).data Z) := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ fun i => ((s n).past i).mono (F.le _) le_rfl
    · apply measurable_pi_lambda
      intro i
      exact ((had _).mono (F.le _) le_rfl).sub ((had _).mono (F.le _) le_rfl)
  have he (n : ℕ) : Continuous (s n).eval := by
    unfold Step.eval Step.path
    fun_prop
  let W := fun ω => (X ω, clock (α ω))
  have hw : AEMeasurable W P := by
    simp only [W, clock_norm]
    exact hX.prodMk (hα.norm.aemeasurable.pow_const 2)
  have := Measure.isProbabilityMeasure_map hw
  have limit (f : (ℝ × ℝ) →ᵇ ℝ) :
      Tendsto (fun n => ∫ v, f ((s n).eval v) ∂P.map ((s n).data Z))
        atTop (𝓝 (∫ z, f z ∂P.map W)) := by
    rw [integral_map hw f.continuous.aestronglyMeasurable]
    have changeLaw (n : ℕ) :
        (∫ v, f ((s n).eval v) ∂P.map ((s n).data Z)) =
        ∫ ω, f ((s n).eval ((s n).data Z ω)) ∂P :=
      integral_map (hd n).aemeasurable (f.continuous.comp (he n)).aestronglyMeasurable
    simp only [changeLaw]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_
      (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_
    · exact fun n => ((f.continuous.comp (he n)).measurable.comp (hd n)).aestronglyMeasurable
    · filter_upwards [hIto] with ω h
      simp only [W, clock_norm]
      exact (f.continuous.tendsto _).comp (h.2.prodMk_nhds (h.1.norm.pow 2))
  constructor
  · rintro rfl
    exact limit
  · intro h
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
      tendsto_nhds_unique (h f) (limit f)
