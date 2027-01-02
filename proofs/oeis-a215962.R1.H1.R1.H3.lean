import OMAReductions.R_oeis_a215962_R1_H1_R1

/-!
# Step H3: `Li x ~ x / log x`

The derivative of `t / log t` is `1 / log t - 1 / log t ^ 2`, so
`li x = x / log x - 2 / log 2 + ∫ t in 2..x, 1 / log t ^ 2`. The last integral is `O (x / log x ^ 2)`,
hence `o (x / log x)`, and the constant is negligible since `log x / x → 0`.
-/

open Filter Asymptotics Topology in
theorem OMA.solution : OMA.R_oeis_a215962_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a215962_R1_H1_R1.H3
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  change Tendsto (fun x : ℝ => OMA.S_oeis_a215962.Li x / (x / Real.log x)) atTop (𝓝 1)
  have small : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] (fun x : ℝ => x / Real.log x) := by
    refine isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx h
      have h1 : 0 < Real.log x := Real.log_pos hx
      have h2 : 0 < x / Real.log x := div_pos (by linarith) h1
      exact absurd h h2.ne'
    · refine Tendsto.congr' (f₁ := fun x => (Real.log x)⁻¹) ?_
        Real.tendsto_log_atTop.inv_tendsto_atTop
      filter_upwards [eventually_gt_atTop 1] with x hx
      have h1 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      have h2 : x ≠ 0 := by linarith
      field_simp
  have hI := (Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO small).tendsto_div_nhds_zero
  have hc : Tendsto (fun x : ℝ => 2 / Real.log 2 * (Real.log x / x)) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using h.const_mul (2 / Real.log 2)
  have hsum := (hI.const_add 1).sub hc
  rw [add_zero, sub_zero] at hsum
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_gt_atTop 2] with x hx
  have hpos : ∀ t ∈ Set.uIcc 2 x, 0 < t ∧ 0 < Real.log t := by
    intro t ht
    rw [Set.uIcc_of_le hx.le] at ht
    exact ⟨by linarith [ht.1], Real.log_pos (by linarith [ht.1])⟩
  have c1 : IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    obtain ⟨p1, p2⟩ := hpos t ht
    exact continuousAt_const.div (Real.continuousAt_log p1.ne') p2.ne'
  have c2 : IntervalIntegrable (fun t => 1 / Real.log t ^ 2) MeasureTheory.volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    obtain ⟨p1, p2⟩ := hpos t ht
    exact continuousAt_const.div ((Real.continuousAt_log p1.ne').pow 2) (pow_ne_zero 2 p2.ne')
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t / Real.log t) (f' := fun t => 1 / Real.log t - 1 / Real.log t ^ 2)
    (a := 2) (b := x) (fun t ht => by
      obtain ⟨p1, p2⟩ := hpos t ht
      have h := (hasDerivAt_id t).div (Real.hasDerivAt_log p1.ne') p2.ne'
      refine h.congr_deriv ?_
      have q1 : t ≠ 0 := p1.ne'
      have q2 : Real.log t ≠ 0 := p2.ne'
      simp only [id]
      field_simp) (c1.sub c2)
  rw [intervalIntegral.integral_sub c1 c2] at ftc
  have hli : OMA.S_oeis_a215962.Li x
      = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
    unfold OMA.S_oeis_a215962.Li
    linarith
  rw [hli]
  have l1 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have l2 : x ≠ 0 := by linarith
  have l3 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  generalize (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) = I
  field_simp
  ring
