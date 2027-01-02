import OMAStatements.S_mo_255393_c2
section
open Filter Topology MeasureTheory OMA.S_mo_255393_c2

lemma ii (Y L : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (integrand Y L) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
  have : t ≠ 0 := (lt_of_lt_of_le (lt_min ha hb) ht.1).ne'
  unfold integrand
  fun_prop (disch := simp [this])

lemma cut_re (Y L R a : ℝ) : (cutoff Y L R a).re = 2 * (∫ t in a..R, integrand Y L t).re := by
  have h : ∀ t, integrand Y L (-t) = starRingEnd ℂ (integrand Y L t) := fun t => by
    simp [integrand, ← Complex.exp_conj, map_ofNat]
    left
    ring_nf
  rw [cutoff, ← intervalIntegral.integral_comp_neg]
  simp_rw [h, intervalIntegral.intervalIntegral_conj]
  simp [two_mul]

theorem OMA.solution : type_of% @OMA.S_mo_255393_c2.main := by
  intro Y L z
  obtain ⟨d, hd, hsmall⟩ := exists_pos_mul_lt one_half_pos (L^2/4)
  have bad : ∀ R : ℝ, 0 < R → (∀ᶠ t in 𝓝[>] (0 : ℝ), dist (cutoff Y L R t) z < d/2) → False := by
    intro R hR hclose
    have hp : Tendsto (fun t : ℝ => t^3/3 + Y*t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_inv_atTop_nhdsGT_zero.eventually
      (((Metric.tendsto_nhds.mp hp _ one_half_pos).and (nhdsWithin_le_nhds (gt_mem_nhds hR))).and
        hclose)).and (eventually_gt_atTop 0))
    obtain ⟨x, hx, n, hn⟩ : ∃ x ≥ N, ∃ n : ℕ, L^2/4*x = n*(2*Real.pi) := by
      let n := ⌈L^2/4*N/(2*Real.pi)⌉₊
      refine ⟨N + (n*(2*Real.pi) - L^2/4*N)/(L^2/4), le_add_of_nonneg_right (div_nonneg
        (sub_nonneg.2 ((div_le_iff₀ Real.two_pi_pos).1 (Nat.le_ceil _))) (by positivity)), n, ?_⟩
      rw [mul_add, mul_div_cancel_of_imp' (fun h => by simp [n, h]), add_sub_cancel]
    have hx0 := (hN x hx).2
    have hb : 0 < x⁻¹ := inv_pos.2 hx0
    have ha : 0 < (x+d)⁻¹ := by positivity
    have hab : (x+d)⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 (by linarith)
    have key : ∀ t ∈ Set.Icc (x+d)⁻¹ x⁻¹, x ≤ t⁻¹ ∧ t⁻¹ ≤ x+d ∧
        (dist (t^3/3 + Y*t) 0 < 1/2 ∧ t < R) ∧ dist (cutoff Y L R t) z < d/2 := by
      intro t ht
      have ht0 := ha.trans_le ht.1
      have h1 := (le_inv_comm₀ hx0 ht0).2 ht.2
      have h := (hN _ (hx.trans h1)).1
      rw [inv_inv] at h
      exact ⟨h1, (inv_le_comm₀ ht0 (by positivity)).2 ht.1, h⟩
    have hm : ∫ t in (x+d)⁻¹..x⁻¹, t^(-2:ℤ) * (1/2) = d/2 := by
      rw [intervalIntegral.integral_mul_const,
        integral_zpow (Or.inr ⟨by decide, Set.notMem_uIcc_of_lt ha hb⟩)]
      norm_num
      ring
    have hi := ii Y L ha hb
    have hlow := hm.ge.trans ((intervalIntegral.integral_mono_on hab
      (intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hm]; positivity))
      ⟨hi.1.re, hi.2.re⟩ fun t ht => by
        obtain ⟨h1, h2, ⟨hpt, -⟩, -⟩ := key t ht
        have hcos : 1/2 ≤ Real.cos (t^3/3 + Y*t + L^2/(4*t)) := by
          rw [show t^3/3 + Y*t + L^2/(4*t) = t^3/3 + Y*t + L^2/4*(t⁻¹-x) + n*(2*Real.pi) by
            rw [← hn]; ring, Real.cos_add_nat_mul_two_pi]
          have h3 : L^2/4*(t⁻¹-x) ≤ L^2/4*d := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h4 : 0 ≤ L^2/4*(t⁻¹-x) := mul_nonneg (by positivity) (by linarith)
          rw [Real.dist_eq, sub_zero, abs_lt] at hpt
          nlinarith [Real.one_sub_sq_div_two_le_cos (x := t^3/3 + Y*t + L^2/4*(t⁻¹-x))]
        change _ ≤ (integrand Y L t).re
        rw [integrand, mul_comm Complex.I, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        simpa [zpow_neg] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 1/t^2)).trans_eq
      (intervalIntegral.intervalIntegral_re hi))
    have hb' := (key _ (Set.right_mem_Icc.2 hab)).2.2
    have hbR := hb'.1.2
    have h := (dist_triangle_right _ _ z).trans_lt
      (add_lt_add (key _ (Set.left_mem_Icc.2 hab)).2.2.2 hb'.2)
    rw [add_halves, dist_eq_norm] at h
    have := (Complex.re_le_norm _).trans_lt h
    rw [Complex.sub_re, cut_re, cut_re,
      ← intervalIntegral.integral_add_adjacent_intervals hi (ii Y L hb hR), Complex.add_re] at this
    change d/2 ≤ (∫ t in (x+d)⁻¹..x⁻¹, integrand Y L t).re at hlow
    linarith
  refine ⟨fun R hR hz => bad R hR (Metric.tendsto_nhds.mp hz _ (half_pos hd)), fun hz => ?_⟩
  obtain ⟨R, h, hR⟩ := ((Metric.tendsto_nhds.mp hz _ (half_pos hd)).curry.and
    (eventually_gt_atTop 0)).exists
  exact bad R hR h
end
