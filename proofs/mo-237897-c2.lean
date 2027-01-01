import OMAStatements.S_mo_237897_c2

open MeasureTheory ProbabilityTheory
open OMA.S_mo_237897_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_237897_c2.main := by
  intro Ω _ P _ a b σ α x hb hσ hα W v hW hB hv t ht
  dsimp only
  have hPath : ∀ᵐ ω ∂P,
      v t ω = pathValue a b σ α x t (fun s => W s ω) := by
    filter_upwards [hv] with ω hω
    obtain ⟨hc, he⟩ := hω
    let g : ℝ → ℝ := fun s => Real.exp (α * v (max s 0) ω)
    let J : ℝ → ℝ := fun s => ∫ u in (0:ℝ)..s, g u
    have hg : Continuous g := by
      apply Real.continuous_exp.comp
      apply continuous_const.mul
      exact hc.comp_continuous (continuous_id.max continuous_const)
        (fun s => le_max_right s 0)
    have hJ (s : ℝ) : HasDerivAt J (g s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter
        hg.continuousAt
    have hEq (s : ℝ) (hs : 0 ≤ s) :
        x + a*s + σ*W s ω = v s ω + b*J s := by
      have hgs : Set.EqOn (fun u => Real.exp (α * v u ω)) g (Set.uIcc 0 s) := by
        rw [Set.uIcc_of_le hs]
        intro u hu
        simp [g, max_eq_left hu.1]
      have hi : IntervalIntegrable (fun u => Real.exp (α * v u ω)) volume 0 s :=
        (hg.intervalIntegrable 0 s).congr (hgs.symm.mono Set.uIoc_subset_uIcc)
      rw [he s hs, intervalIntegral.integral_sub, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hgs]
      · dsimp [J]
        ring
      · exact intervalIntegrable_const
      · exact hi.const_mul b
    let D : ℝ → ℝ := fun s => Real.exp (α*b*J s) * (α*b*g s)
    have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (α*b*J r)) (D s) s :=
      ((hJ s).const_mul (α*b)).exp
    have hdcont : Continuous D := by
      have hjc : Continuous J := continuous_iff_continuousAt.mpr fun s => (hJ s).continuousAt
      exact (Real.continuous_exp.comp (continuous_const.mul hjc)).mul
        (continuous_const.mul hg)
    have hFTC :
        (∫ s in (0:ℝ)..t, α*b*Real.exp (α*(x+a*s+σ*W s ω))) =
          Real.exp (α*b*J t) - 1 := by
      calc
        _ = ∫ s in (0:ℝ)..t, D s := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le ht]
          intro s hs
          change α*b*Real.exp (α*(x+a*s+σ*W s ω)) = D s
          rw [hEq s hs.1, show α*(v s ω+b*J s) = α*v s ω + α*b*J s by ring,
            Real.exp_add]
          simp only [D, g, max_eq_left hs.1]
          ring
        _ = _ := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
            (hdcont.intervalIntegrable _ _)]
          simp [J]
    rw [intervalIntegral.integral_const_mul] at hFTC
    unfold pathValue
    rw [show 1 + α*b*(∫ s in (0:ℝ)..t, Real.exp (α*(x+a*s+σ*W s ω))) =
      Real.exp (α*b*J t) by linarith, Real.log_exp, hEq t ht]
    field_simp
    <;> ring
  let F := fun ω => pathValue a b σ α x t (fun s => W s ω)
  let G := fun p : ℝ × Ω => Real.exp (α * (x + a*p.1 + σ*W p.1 p.2))
  have hG : Measurable G := Real.measurable_exp.comp
    (measurable_const.mul ((measurable_const.add (measurable_const.mul measurable_fst)).add
      (measurable_const.mul hW)))
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let L : Ω → ℝ := fun ω => ∫ s, G (s, ω) ∂μ
  have hLaw (s : ℝ) (hs : 0 ≤ s) : HasLaw (W s) (gaussianReal 0 ⟨s, hs⟩) P :=
    hB.toIsPreBrownianReal.hasLaw_eval ⟨s, hs⟩
  have hfac (s : ℝ) (ω : Ω) :
      G (s,ω) = Real.exp (α * (x+a*s)) * Real.exp ((α*σ)*W s ω) := by
    dsimp [G]
    rw [← Real.exp_add]
    congr 1
    ring
  let C : ℝ → ℝ := fun s => Real.exp (α*(x+a*s)) * Real.exp (s*(α*σ)^2/2)
  have hCalc (s : ℝ) (hs : 0 ≤ s) :
      (∫ ω, ‖G (s,ω)‖ ∂P) = C s := by
    have hn (ω : Ω) : ‖G (s,ω)‖ = G (s,ω) :=
      Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hn, hfac]
    rw [integral_const_mul]
    change Real.exp (α*(x+a*s)) * mgf (W s) P (α*σ) = C s
    rw [mgf_gaussianReal (hLaw s hs).map_eq]
    simp [C, NNReal.coe_mk] <;> exact Or.inl rfl
  have hprod : Integrable G (μ.prod P) := by
    have hs : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 t :=
      ae_restrict_mem measurableSet_Ioc
    refine (integrable_prod_iff hG.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hs] with s hs
      simp_rw [hfac]
      apply Integrable.const_mul
      rw [← mgf_pos_iff, mgf_gaussianReal (hLaw s hs.1.le).map_eq]
      positivity
    · have hC : Continuous C := by fun_prop
      have hi : Integrable C μ := hC.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      apply hi.congr
      filter_upwards [hs] with s hs
      exact (hCalc s hs.1.le).symm
  have hL : Integrable L P := hprod.integral_prod_right
  have hLpos (ω : Ω) : 0 ≤ L ω := integral_nonneg fun _ => Real.exp_nonneg _
  let A : Ω → ℝ := fun ω => 1 + α*b*L ω
  have hA : Integrable A P := (integrable_const 1).add (hL.const_mul (α*b))
  have hAL (ω : Ω) : 1 ≤ A ω := by
    dsimp [A]
    linarith [mul_nonneg (mul_nonneg hα.le hb.le) (hLpos ω)]
  have hlog : MemLp (fun ω => Real.log (A ω)) 2 P := by
    have hmLog : AEStronglyMeasurable (fun ω => Real.log (A ω)) P :=
      Real.measurable_log.comp_aemeasurable hA.aemeasurable |>.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hmLog).2
      ((hA.const_mul 4).mono (hmLog.pow 2) ?_)
    filter_upwards with ω
    have hp : 0 < A ω := lt_of_lt_of_le zero_lt_one (hAL ω)
    have h0 := Real.log_nonneg (hAL ω)
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
    rw [Real.log_sqrt hp.le] at h1
    have hs := Real.sq_sqrt hp.le
    have h2 : Real.log (A ω) ≤ 2 * Real.sqrt (A ω) := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2)
      (add_nonneg h0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg (A ω))))]
  have hWt : MemLp (W t) 2 P := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t, ht⟩).memLp_two
  have hm : MemLp F 2 P := by
    have hbase : MemLp (fun ω => x+a*t+σ*W t ω) 2 P :=
      (memLp_const (μ := P) (p := 2) (x+a*t)).add (hWt.const_mul σ)
    have hdiv : MemLp (fun ω => Real.log (A ω) / α) 2 P := by
      simpa only [div_eq_mul_inv, mul_comm] using hlog.const_mul α⁻¹
    have hf : F = fun ω => (x+a*t+σ*W t ω) - Real.log (A ω) / α := by
      funext ω
      unfold F pathValue A L
      rw [intervalIntegral.integral_of_le ht]
    rw [hf]
    exact hbase.sub hdiv
  have hvF : v t =ᵐ[P] F := hPath
  have hm' : MemLp (v t) 2 P := hm.ae_eq hvF.symm
  refine ⟨hm', integral_congr_ae hvF, ?_⟩
  rw [variance_eq_integral hm'.aemeasurable]
  change (∫ ω, (v t ω - ∫ z, v t z ∂P)^2 ∂P) =
    ∫ ω, (F ω - ∫ z, F z ∂P)^2 ∂P
  apply integral_congr_ae
  filter_upwards [hvF] with ω hω
  rw [hω, integral_congr_ae hvF]
