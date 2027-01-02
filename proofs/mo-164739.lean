import OMAStatements.S_mo_164739

section

open MeasureTheory ProbabilityTheory Polynomial

namespace OMA.A164739

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → ℝ}

lemma integrable_poly (p : ℝ[X]) : Integrable (fun x : ℝ => aeval x p) (gaussianReal 0 1) := by
  simp only [aeval_eq_sum_range, smul_eq_mul]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) i).const_mul _

lemma integrable_vol (p : ℝ[X]) : Integrable (fun x => gaussianPDFReal 0 1 x * aeval x p) := by
  have := integrable_poly p
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at this
  simpa [toReal_gaussianPDF] using this

-- Gaussian integration by parts
lemma stein (p : ℝ[X]) : ∫ x, aeval x (X * p - derivative p) ∂(gaussianReal 0 1) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => -(gaussianPDFReal 0 1 x * aeval x p)) (fun x => ?_) (integrable_vol _)
    (integrable_vol _).neg
  have h : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact ((((hasDerivAt_pow 2 x).neg.div_const 2).exp).const_mul _).congr_deriv (by simp; ring)
  exact (h.mul (p.hasDerivAt_aeval x)).neg.congr_deriv (by simp; ring)

lemma int_mul (hA : HasLaw A (gaussianReal 0 1) P) (hB : HasLaw B (gaussianReal 0 1) P)
    (f g : ℝ[X]) : Integrable (fun ω => aeval (A ω) f * aeval (B ω) g) P := by
  have h : ∀ p : ℝ[X], MemLp (fun x => aeval x p) 2 (gaussianReal 0 1) := fun p =>
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simp only [← map_pow]; exact integrable_poly _)
  exact ((hA.map_eq ▸ h f).comp_of_map hA.aemeasurable).integrable_mul
    ((hB.map_eq ▸ h g).comp_of_map hB.aemeasurable)

-- Integration by parts for a correlated pair, by Fubini on the law of (A, B - ρ A)
lemma stein2 (ρ : ℝ) (hA : HasLaw A (gaussianReal 0 1) P) (hB : HasLaw B (gaussianReal 0 1) P)
    (hZ : AEMeasurable (fun ω => B ω - ρ * A ω) P) (hi : IndepFun A (fun ω => B ω - ρ * A ω) P)
    (f g : ℝ[X]) : ∫ ω, aeval (A ω) (X * f - derivative f) * aeval (B ω) g ∂P
      = ρ * ∫ ω, aeval (A ω) f * aeval (B ω) (derivative g) ∂P := by
  have := hA.isProbabilityMeasure
  have hAZ := hi.hasLaw_prod hA ⟨hZ, rfl⟩
  let F : ℝ × ℝ → ℝ := fun y => aeval y.1 (X * f - derivative f) * aeval (ρ * y.1 + y.2) g
    - ρ * (aeval y.1 f * aeval (ρ * y.1 + y.2) (derivative g))
  have hF : Continuous F := by fun_prop
  have i1 := int_mul hA hB (X * f - derivative f) g
  have i2 := (int_mul hA hB f (derivative g)).const_mul ρ
  have h : ∫ ω, F (A ω, B ω - ρ * A ω) ∂P = 0 := by
    refine (hAZ.integral_comp hF.aestronglyMeasurable).trans ?_
    rw [integral_prod_symm]
    · refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
      exact (integral_congr_ae (ae_of_all _ fun x => by
        simp [F, derivative_comp]; ring)).trans (stein (f * g.comp (C ρ * X + C z)))
    · rw [← hAZ.map_eq]
      refine (integrable_map_measure hF.aestronglyMeasurable hAZ.aemeasurable).2 ?_
      simpa only [F, Function.comp_def, add_sub_cancel] using! i1.sub i2
  simp only [F, add_sub_cancel] at h
  rwa [integral_sub i1 i2, integral_const_mul, sub_eq_zero] at h

noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (algebraMap ℤ ℝ)

lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  simp [He, hermite_succ, derivative_map]

lemma derivative_He (n : ℕ) : derivative (He (n + 1)) = ((n : ℝ[X]) + 1) * He n := by
  induction n with
  | zero => simp [He, hermite_succ]
  | succ n ih =>
    rw [He_succ (n + 1), derivative_sub, derivative_mul, ih]
    simp [derivative_mul, He_succ n]
    ring

end OMA.A164739

theorem OMA.solution : type_of% @OMA.S_mo_164739.main := by
  intro Ω H _ _ _ P W hW hmean hcov h g hh hg n m
  have m2 := fun a => (hW.hasGaussianLaw_eval a).memLp_two
  have law : ∀ a, ‖a‖ = 1 → HasLaw (W a) (gaussianReal 0 1) P := fun a ha => by
    have hA := hW.hasGaussianLaw_eval a
    refine ⟨hA.aemeasurable, ?_⟩
    rw [hA.map_eq_gaussianReal, variance_of_integral_eq_zero hA.aemeasurable (hmean a), hmean a]
    simp [pow_two, hcov, ha]
  have := (law h hh).isProbabilityMeasure
  have c : ∀ a b, cov[W a, W b; P] = inner ℝ a b := fun a b => by simp [covariance, hmean, hcov]
  have hAZ : HasGaussianLaw (fun ω => (W h ω, W g ω - inner ℝ h g * W h ω)) P :=
    (hW.hasGaussianLaw_prodMk (s := h) (t := g)).map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - inner ℝ h g • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have S := A164739.stein2 (inner ℝ h g) (law h hh) (law g hg) hAZ.snd.aemeasurable
    (hAZ.indepFun_of_covariance_eq_zero (by
      rw [covariance_fun_sub_right (m2 h) (m2 g) ((m2 h).const_mul _), covariance_const_mul_right,
        c, c, real_inner_self_eq_norm_sq, hh]
      ring))
  simp only [← aeval_map_algebraMap ℝ _ (hermite _)]
  change ∫ ω, aeval (W h ω) (A164739.He n) * aeval (W g ω) (A164739.He m) ∂P = _
  induction n generalizing m with
  | zero =>
    have e := (law g hg).integral_comp (f := fun x : ℝ => aeval x (A164739.He m)) (by fun_prop)
    simp only [Function.comp_def] at e
    have h0 : A164739.He 0 = 1 := by simp [A164739.He]
    cases m with
    | zero => simp [h0]
    | succ k =>
      simp only [h0, map_one, one_mul]
      rw [e, A164739.He_succ, A164739.stein]
      simp
  | succ n ih =>
    rw [A164739.He_succ, S]
    cases m with
    | zero => simp [A164739.He]
    | succ k =>
      rw [A164739.derivative_He]
      simp only [map_mul, map_add, map_natCast, map_one, mul_left_comm (aeval _ (A164739.He n)),
        integral_const_mul, ih]
      by_cases hk : n = k
      · subst hk; simp [Nat.factorial_succ]; ring
      · simp [hk]

end
