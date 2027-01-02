import OMAStatements.S_mo_385298_c2

open OMA.S_mo_385298_c2

private theorem radial_sq (z : ℂ) : ‖radial z‖ ^ 2 = ‖z‖ := by
  by_cases h : z = 0
  · simp [h, radial]
  rw [radial, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (norm_nonneg _)]
  exact div_eq_iff (norm_ne_zero_iff.mpr h) |>.mpr (pow_two _)

private theorem mass_pos {r : ℕ} (x : Fin r → ℂ) (hx : x ≠ 0) :
    0 < ∑ i, ‖x i‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
    ⟨i, Finset.mem_univ _, norm_pos_iff.mpr hi⟩

private theorem lifted_sq {r : ℕ} (x : Fin r → ℂ) (i : Fin r) :
    ‖liftSphere x i‖ ^ 2 = ‖x i‖ / ∑ j, ‖x j‖ := by
  rw [liftSphere, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, radial_sq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]

private theorem chart_obstruction : ¬ DifferentiableAt ℝ chart 0 := by
  intro h
  have f (t : ℝ) : chart t = |t| / (1 + |t|) := by
    simp [chart, alg, Fin.sum_univ_two, Complex.norm_real]
  have g : (fun t => chart t / (1 - chart t)) = abs := by
    funext t
    rw [f]
    have hp : 0 < 1 + |t| := by positivity
    have hn : 1 - |t| / (1 + |t|) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_gt ((div_lt_iff₀ hp).mpr (by linarith))
    field_simp
    ring
  apply not_differentiableAt_abs_zero
  rw [← g]
  exact h.div (differentiableAt_const _ |>.sub h) (by simp [f])

theorem OMA.solution : type_of% @OMA.S_mo_385298_c2.main := by
  refine ⟨chart_obstruction, ?_, ?_, ?_⟩
  · intro r v
    constructor
    · simp [omega, mul_comm]
    intro h
    have he := h (fun i => Complex.I * v i)
    simp only [omega, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add, mul_neg, sub_neg_eq_add] at he
    have hp : ∀ i ∈ Finset.univ, 0 ≤ 2 * ((v i).re * (v i).re + (v i).im * (v i).im) :=
      fun i _ => mul_nonneg (by norm_num) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hp).mp he i (Finset.mem_univ _)
    rw [← Complex.normSq_apply, ← Complex.sq_norm] at hi
    simpa using hi
  · intro r a z v
    constructor
    · intro i
      simpa [generator] using
        (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (Complex.I * a i)).cexp.mul_const (z i))
    unfold energy omega
    apply HasDerivAt.fun_sum
    intro i _
    have d (b c : ℝ) := (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add b)
    convert (((d (z i).re (v i).re).mul (d (z i).re (v i).re)).add
      ((d (z i).im (v i).im).mul (d (z i).im (v i).im))).const_mul (a i) using 1
    · ext t
      simp
    · funext t
      simp [Complex.sq_norm, Complex.normSq_apply]
    · simp [generator]
      ring
  · intro r n A x hx
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [lifted_sq, ← Finset.sum_div]
      exact div_self (mass_pos x hx).ne'
    · intro c hc u hu
      refine ⟨c / (‖c‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr hc)]
      intro i
      simp only [liftSphere, radial, norm_mul, hu, mul_one, ← Finset.mul_sum,
        Real.sqrt_mul (norm_nonneg c), Complex.ofReal_mul]
      have eq : (‖c‖ : ℂ) = (Real.sqrt ‖c‖ : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
      generalize (Real.sqrt ‖c‖ : ℂ) = b at *
      rw [eq]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · intro j
      simp only [energy, alg, lifted_sq, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
