import OMAStatements.S_mo_155757_c2

open MeasureTheory ProbabilityTheory Finset

theorem OMA.solution : type_of% @OMA.S_mo_155757_c2.main := by
  intro L D hL hD
  have hd : 1 < D := hL.trans hD
  have hp : 0 < D := zero_lt_one.trans hd
  refine ⟨by positivity, (div_lt_one hp).2 hd, ?_⟩
  intro Ω m μ pm n X hind hm hb S u hu
  have gap := (div_le_iff₀ (sub_pos.mpr hD)).mp hu
  have up : 0 < u := lt_of_lt_of_le (one_div_pos.mpr (sub_pos.mpr hD)) hu
  let A := {ω | D * u < S ω}
  let B := {ω | L * u < S ω}
  have hi (i : Fin n) : Integrable (X i) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hm i).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]
    exact (hb i ω).2
  have hS : Integrable S μ := integrable_finsetSum univ (fun i _ => hi i)
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (Finset.measurable_fun_sum _ (fun i _ => hm i))
  -- Removing any one summand leaves a tail event independent of that summand.
  have term (i : Fin n) :
      (∫ ω in A, X i ω ∂μ) ≤ μ.real B * ∫ ω, X i ω ∂μ := by
    let R := ∑ j ∈ univ.erase i, X j
    let C := R ⁻¹' Set.Ioi (L * u)
    have split (ω : Ω) : R ω + X i ω = S ω := by
      simp only [R, S, Finset.sum_apply]
      exact sum_erase_add univ (fun j => X j ω) (mem_univ i)
    have ac : A ⊆ C := by
      intro ω hw
      change D * u < S ω at hw
      change L * u < R ω
      linarith [split ω, (hb i ω).2]
    have cb : C ⊆ B := by
      intro ω hw
      change L * u < R ω at hw
      change L * u < S ω
      linarith [split ω, (hb i ω).1]
    have mr : Measurable R := by
      unfold R
      simpa only [← Finset.sum_apply] using
        (Finset.measurable_fun_sum (univ.erase i) (fun j _ => hm j))
    have ir : Indep (MeasurableSpace.comap R inferInstance)
        (MeasurableSpace.comap (X i) inferInstance) μ :=
      hind.indepFun_finsetSum_of_notMem hm (notMem_erase i univ)
    have mc : MeasurableSet[MeasurableSpace.comap R inferInstance] C :=
      ⟨Set.Ioi (L * u), measurableSet_Ioi, rfl⟩
    calc
      _ ≤ ∫ ω in C, X i ω ∂μ :=
        setIntegral_mono_set (hi i).integrableOn
          (ae_of_all _ fun ω => (hb i ω).1) (ae_of_all _ fun ω => @ac ω)
      _ = μ.real C * ∫ ω, X i ω ∂μ :=
        ir.setIntegral_eq_mul (f := id) mr.comap_le (hm i).aemeasurable mc
          measurable_id.aestronglyMeasurable
      _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono cb)
        (integral_nonneg fun ω => (hb i ω).1)
  have bound : μ.real A * (D * u) ≤ μ.real B * u := by
    calc
      _ = ∫ _ in A, D * u ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in A, S ω ∂μ :=
        setIntegral_mono_on (integrableOn_const) hS.integrableOn hA
          (fun _ hw => le_of_lt hw)
      _ = ∑ i, ∫ ω in A, X i ω ∂μ :=
        integral_finsetSum univ (fun i _ => (hi i).restrict)
      _ ≤ ∑ i, μ.real B * ∫ ω, X i ω ∂μ := sum_le_sum fun i _ => term i
      _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (μ.real B * ·) (integral_finsetSum univ (fun i _ => hi i)).symm
  rw [← mul_assoc] at bound
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hp).2 (le_of_mul_le_mul_right bound up)
