import OMAStatements.S_mo_462443_c2

open Real MeasureTheory Set Filter OMA.S_mo_462443_c2

private theorem wave_deriv (w x : ℝ) :
    HasDerivAt (wave w) (cos (w * x)) x := by
  by_cases hw : w = 0
  · subst w
    unfold wave
    simpa using (hasDerivAt_id' x)
  have h : wave w = fun t => sin (w * t) / w := by
    funext t
    by_cases ht : t = 0
    · simp [wave, ht]
    rw [wave, sinc_of_ne_zero (mul_ne_zero hw ht)]
    field_simp
  rw [h]
  have hd := ((hasDerivAt_id' x).const_mul w).sin.div_const w
  simpa [hw, mul_div_cancel_right₀] using hd

private theorem kernel_deriv (a b k x : ℝ) :
    HasDerivAt (kernel a b k) (cos (a*x) * cos (b*x) * cos (k*x)) x := by
  unfold kernel
  have h : (cos ((k+a+b)*x) + cos ((k+a-b)*x) + cos ((k-a+b)*x) +
      cos ((k-a-b)*x)) / 4 = cos (a*x) * cos (b*x) * cos (k*x) := by
    simp only [add_mul, sub_mul, cos_add, cos_sub, sin_add, sin_sub]
    ring
  rw [← h]
  exact ((((wave_deriv (k+a+b) x).add (wave_deriv (k+a-b) x)).add
    (wave_deriv (k-a+b) x)).add (wave_deriv (k-a-b) x)).div_const 4

theorem OMA.solution : type_of% @OMA.S_mo_462443_c2.main := by
  intro α β k
  constructor
  · simp [primitive, kernel, wave]
  intro x
  let S := Icc (0 : ℝ) π
  let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict (S ×ˢ S)
  let F := fun (t : ℝ) (p : ℝ × ℝ) => kernel (α * cos p.1) (β * cos p.2) k t
  let D := fun (t : ℝ) (p : ℝ × ℝ) =>
    cos (α * t * cos p.1) * cos (β * t * cos p.2) * cos (k * t)
  have hc (t : ℝ) : Continuous (F t) := by
    unfold F kernel wave
    have := continuous_sinc
    fun_prop
  have hi {f : ℝ × ℝ → ℝ} (h : Continuous f) : Integrable f μ := by
    exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hd : HasDerivAt (fun t => ∫ p, F t p ∂μ) (∫ p, D x p ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun _ => (1 : ℝ)) (s := univ)
      univ_mem (.of_forall fun t => (hc t).aestronglyMeasurable)
      (hi (hc x)) (show Continuous (D x) by unfold D; fun_prop).aestronglyMeasurable
      ?_ (hi continuous_const) ?_).2
    · refine .of_forall fun p t _ => ?_
      simp only [D, norm_mul, Real.norm_eq_abs]
      exact mul_le_one₀ (mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))
        (abs_nonneg _) (abs_cos_le_one _)
    · refine .of_forall fun p t _ => ?_
      unfold F D
      rw [mul_right_comm α t, mul_right_comm β t]
      exact kernel_deriv _ _ _ _
  have he : (∫ p, D x p ∂μ) / π ^ 2 = J₀ (α*x) * J₀ (β*x) * cos (k*x) := by
    unfold D μ J₀ S
    rw [← Measure.prod_restrict, integral_mul_const,
      integral_prod_mul (fun t => cos (α*x*cos t)) (fun t => cos (β*x*cos t))]
    ring
  rw [← he]
  exact hd.div_const _
