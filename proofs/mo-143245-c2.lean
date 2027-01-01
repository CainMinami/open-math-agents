import OMAStatements.S_mo_143245_c2
open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Set
open scoped NNReal Topology
open OMA.S_mo_143245_c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma clip_bound (R : ℕ) (x : ℝ) : ‖clip R x‖ ≤ (R : ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg (α := ℝ) R)]) (min_le_left _ _)⟩

private lemma series (Y : Ω → ℝ) (hY : Measurable Y) (C : ℝ) (hC : ∀ w, ‖Y w‖ ≤ C)
    (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k * (((∫ w, Y w ^ k ∂P) : ℝ) : ℂ) / k.factorial)
      (∫ w, Complex.exp (z * Y w) ∂P) := by
  have h : HasSum (fun k : ℕ => ∫ w, (z * (Y w : ℂ)) ^ k / (k.factorial : ℂ) ∂P)
      (∫ w, Complex.exp (z * Y w) ∂P) := by
    apply hasSum_integral_of_dominated_convergence
      (fun k _ => (‖z‖ * C) ^ k / (k.factorial : ℝ))
    · intro k
      exact (by fun_prop : Measurable (fun w => (z * (Y w : ℂ)) ^ k /
        (k.factorial : ℂ))).aestronglyMeasurable
    · intro k
      filter_upwards with w
      simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hC w) (norm_nonneg z)) k)
        (by positivity)
    · exact ae_of_all _ fun _ => (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * C)).summable
    · exact integrable_const _
    · rw [Complex.exp_eq_exp_ℂ]
      exact ae_of_all _ fun w => NormedSpace.expSeries_div_hasSum_exp _
  simpa only [mul_pow, integral_div, integral_const_mul, ← Complex.ofReal_pow,
    integral_complex_ofReal] using h

private lemma moment_eq (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (t : ℝ) (q m b : ℝ → ℝ) (c : ℝ → ℝ≥0) (R k : ℕ)
    (F : Ω → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    (he : ∀ w s, F w s = clip R (q s * Real.exp (m s + b s * B (c s) w))) :
    moment t q m b c R k = ∫ w, (∫ s in Icc 0 t, F w s) ^ k ∂P := by
  let ν : Measure ℝ := volume.restrict (Icc 0 t)
  let ρ := Measure.pi (fun _ : Fin k => ν)
  let G := fun (w : Ω) (s : Fin k → ℝ) => ∏ i, F w (s i)
  have hG : Integrable (Function.uncurry G) (P.prod ρ) := by
    refine Integrable.of_bound ?_ ((R : ℝ)^k) ?_
    · apply Measurable.aestronglyMeasurable
      unfold G Function.uncurry
      apply Finset.measurable_prod
      intro i _
      exact hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    · filter_upwards with x
      change ‖∏ i, F x.1 (x.2 i)‖ ≤ _
      rw [norm_prod]
      calc
        _ ≤ ∏ _i : Fin k, (R : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => by rw [he]; exact clip_bound _ _)
        _ = _ := by simp
  symm
  calc
    _ = ∫ w, ∫ s, G w s ∂ρ ∂P := by
      apply integral_congr_ae
      filter_upwards with w
      simp only [G, ρ, integral_fintype_prod_eq_pow, Fintype.card_fin, ν]
    _ = ∫ s, ∫ w, G w s ∂P ∂ρ := integral_integral_swap hG
    _ = _ := by
      unfold OMA.S_mo_143245_c2.moment
      apply integral_congr_ae
      filter_upwards with s
      let g := fun z : ↥(times c s) → ℝ => ∏ i : Fin k,
        clip R (q (s i) * Real.exp (m (s i) + b (s i) * z (idx c s i)))
      have hg : Measurable g := by unfold g clip; fun_prop
      rw [← (hB.hasLaw (times c s)).integral_comp (f := g) hg.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with w
      simp only [G, he]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_143245_c2.main := by
  intro Ω inst P hP B hB hjoint t ht q m b c hq hm hb hc u
  let X := fun (w : Ω) (s : ℝ) => q s * Real.exp (m s + b s * B (c s) w)
  let F := fun (R : ℕ) (w : Ω) (s : ℝ) => clip R (X w s)
  let ν : Measure ℝ := volume.restrict (Icc 0 t)
  let Y := fun (R : ℕ) (w : Ω) => ∫ s, F R w s ∂ν
  let z := (u : ℂ) * Complex.I
  have hF (R : ℕ) : Measurable (Function.uncurry (F R)) := by
    have h : Measurable (fun p : Ω × ℝ => B (c p.2) p.1) :=
      hjoint.comp ((hc.measurable.comp measurable_snd).prodMk measurable_fst)
    unfold F X clip Function.uncurry
    fun_prop
  have hY (R : ℕ) : Measurable (Y R) :=
    ((hF R).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hs (R : ℕ) : HasSum (fun k : ℕ =>
      z ^ k * (OMA.S_mo_143245_c2.moment t q m b c R k : ℂ) / k.factorial)
      (∫ w, Complex.exp (z * Y R w) ∂P) := by
    simp_rw [moment_eq B hB t q m b c R _ (F R) (hF R) (fun _ _ => rfl)]
    refine series (P := P) (Y R) (hY R) ((R : ℝ) * ν.real univ) ?_ z
    intro w
    exact norm_integral_le_of_norm_le_const (μ := ν) (f := F R w) (ae_of_all _ fun s => clip_bound R (X w s))
  refine ⟨fun R => (hs R).summable, ?_⟩
  simp_rw [show ∀ R, (∑' k : ℕ, ((u : ℂ) * Complex.I)^k *
      (OMA.S_mo_143245_c2.moment t q m b c R k : ℂ) / k.factorial) = (∫ w, Complex.exp (z * Y R w) ∂P) from fun R => (hs R).tsum_eq]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro R
    have hy := hY R
    exact (by fun_prop : Measurable (fun w => Complex.exp (z * Y R w))).aestronglyMeasurable
  · exact integrable_const _
  · intro R
    filter_upwards with w
    change ‖Complex.exp (z * (Y R w : ℂ))‖ ≤ 1
    unfold z
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [hB.cont] with w hw
    have hx : Continuous (X w) :=
      hq.mul (hm.add (hb.mul (hw.comp hc))).rexp
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hx.continuousOn (s := Icc 0 t))
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with R hR
    have he : Y R w = ∫ s in Icc 0 t, X w s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs'
      have ha := (abs_le.mp (show |X w s| ≤ (R : ℝ) by
        rw [← Real.norm_eq_abs]; exact (hC s hs').trans hR))
      exact (show clip R (X w s) = X w s by
        unfold clip; rw [min_eq_right ha.2, max_eq_right ha.1])
    rw [he]
