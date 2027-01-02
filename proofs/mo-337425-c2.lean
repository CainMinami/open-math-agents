import OMAStatements.S_mo_337425_c2

open Real Topology

theorem OMA.solution : type_of% @OMA.S_mo_337425_c2.main := by
  intro ν _ u hu
  obtain ⟨hc, _, hi, _⟩ := hu
  let v := fun p : ℝ × ℝ × ℝ => u (max p.1 0, p.2)
  have hv : Continuous v := by
    apply hc.comp_continuous (f := fun p : ℝ × ℝ × ℝ => (max p.1 0, p.2))
    · fun_prop
    · intro p
      exact le_max_right p.1 (0 : ℝ)
  let row := fun p : ℝ × ℝ => ∫ y in -π..π, v (p.1, p.2, y) ^ 2
  have hr : Continuous row := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (y : ℝ) => v (p.1, p.2, y) ^ 2)
    unfold Function.uncurry
    fun_prop
  let E := fun t : ℝ => ∫ x in -π..π, row (t, x)
  have he : Continuous E := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x : ℝ => row (t, x))
    exact hr
  have hzero : E 0 = 2 * π ^ 2 := by
    simp only [E, row, v, max_self, hi, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul, integral_sin_sq,
      sin_neg, sin_pi]
    ring
  have hlt : exp (-√ν * 0) < √(E 0) := by
    rw [mul_zero, exp_zero, hzero, Real.lt_sqrt zero_le_one]
    nlinarith [Real.pi_gt_three]
  have hn := (show Continuous (fun t : ℝ => exp (-√ν * t)) by fun_prop).continuousAt
    |>.eventually_lt he.sqrt.continuousAt hlt
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨δ, hd, fun t ht htδ => ?_⟩
  have h := hδ (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
  simpa only [E, row, v, max_eq_left ht.le] using h
