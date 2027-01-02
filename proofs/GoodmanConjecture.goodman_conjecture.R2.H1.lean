import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R2

/-
Step GoodmanConjecture.goodman_conjecture.R2.H1:
Rogosinski (1932) for all `p ≥ 1` and `n > p`:
every normalized `p`-valent function with real Taylor coefficients and
`(f (r * exp (I * θ))).im * sin θ ≥ 0` on the disk satisfies `‖coeff f n‖ ≤ n * ‖coeff f 1‖`,
and hence `‖coeff f n‖ ≤ goodmanBound f p n`.
-/

namespace OMA.Proof_GoodmanConjecture_goodman_conjecture_R2_H1

open Complex Real MeasureTheory GoodmanConjecture
open OMA.R_GoodmanConjecture_goodman_conjecture_R2

/-- For every `r ∈ (0, 1)`, `r ^ n * |(coeff f n).re| ≤ n * r * (coeff f 1).re`. -/
lemma coeff_re_bound_at_radius {f : ℂ → ℂ} (hf : AnalyticOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ θ : ℝ, 0 ≤ (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ) :
    r ^ n * |(coeff f n).re| ≤ (n : ℝ) * r * (coeff f 1).re := by
  have hfn := pi_mul_pow_mul_coeff_re hf hr0 hr1 hn
  have hf1 := pi_mul_pow_mul_coeff_re hf hr0 hr1 le_rfl
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont_f : Continuous (fun θ : ℝ => (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) := by
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr1
    have hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
      ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf).differentiableOn).mono hsub
    have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      fun_prop
    exact Complex.continuous_im.comp (hdiff.continuousOn.comp_continuous hmap fun θ => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hint_n : IntervalIntegrable (fun θ : ℝ =>
      Real.sin ((n : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im)
      volume 0 (2 * Real.pi) :=
    ((by fun_prop : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ))).mul hcont_f).intervalIntegrable _ _
  have hint_1 : IntervalIntegrable (fun θ : ℝ =>
      (n : ℝ) * (Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((Real.continuous_sin.mul hcont_f))).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      ‖Real.sin ((n : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im‖ ≤
      (n : ℝ) * (Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) := by
    intro θ
    rw [Real.norm_eq_abs, abs_mul]
    have hsn := abs_sin_nat_mul_le n θ
    have habs_eq : |Real.sin θ| * |(f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im| =
        Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im := by
      rw [← abs_mul, abs_of_nonneg (by rw [mul_comm]; exact hpos θ)]
    calc |Real.sin ((n : ℝ) * θ)| * |(f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im|
        ≤ ((n : ℝ) * |Real.sin θ|) * |(f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im| :=
          mul_le_mul_of_nonneg_right hsn (abs_nonneg _)
      _ = (n : ℝ) * (|Real.sin θ| * |(f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im|) := by
          ring
      _ = (n : ℝ) * (Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) := by
          rw [habs_eq]
  have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((n : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (n : ℝ) * (Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) := by
    have h02 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.sin ((n : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Real.sin ((n : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im‖ :=
          intervalIntegral.norm_integral_le_integral_norm h02
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (n : ℝ) * (Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) :=
          intervalIntegral.integral_mono_on h02 hint_n.norm hint_1 (fun θ _ => hpt θ)
  rw [← hfn, intervalIntegral.integral_const_mul] at hint_le
  have hf1' : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) =
      Real.pi * r * (coeff f 1).re := by
    simpa using hf1.symm
  rw [hf1', Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpi,
    abs_of_pos (pow_pos hr0 n)] at hint_le
  nlinarith

end OMA.Proof_GoodmanConjecture_goodman_conjecture_R2_H1

theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R2.H1 := by
  intro f p n hf _ hpn hreal hpos
  open Complex Real GoodmanConjecture OMA.R_GoodmanConjecture_goodman_conjecture_R2
    OMA.Proof_GoodmanConjecture_goodman_conjecture_R2_H1 in
  have hp1 : 1 ≤ p := hf.one_le_p
  have hn1 : 1 ≤ n := by omega
  have hnorm_eq : ∀ k : ℕ, ‖coeff f k‖ = |(coeff f k).re| := by
    intro k
    have hz : coeff f k = ((coeff f k).re : ℂ) := Complex.ext rfl (by simp [hreal k])
    conv_lhs => rw [hz]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hbound_r : ∀ r : ℝ, 0 < r → r < 1 →
      r ^ n * ‖coeff f n‖ ≤ (n : ℝ) * r * ‖coeff f 1‖ := by
    intro r hr0 hr1
    rw [hnorm_eq n, hnorm_eq 1]
    have h1 := coeff_re_bound_at_radius hf.analyticOn hr0 hr1 hn1 (hpos r hr0 hr1)
    have h2 : (coeff f 1).re ≤ |(coeff f 1).re| := le_abs_self _
    have hnr : (0 : ℝ) ≤ (n : ℝ) * r := by positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hnr)
  have hlim : ‖coeff f n‖ ≤ (n : ℝ) * ‖coeff f 1‖ := by
    have htend : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2))
        Filter.atTop (nhds (1 : ℝ)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun k => ?_
        simp only [Function.comp_apply]
        push_cast
        ring
      simpa using tendsto_const_nhds.sub h0
    have hlhs : Filter.Tendsto (fun k : ℕ => ((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ n * ‖coeff f n‖)
        Filter.atTop (nhds (‖coeff f n‖)) := by
      simpa using (htend.pow n).mul_const ‖coeff f n‖
    have hrhs : Filter.Tendsto (fun k : ℕ => (n : ℝ) * ((1 : ℝ) - 1 / ((k : ℝ) + 2)) * ‖coeff f 1‖)
        Filter.atTop (nhds ((n : ℝ) * ‖coeff f 1‖)) := by
      simpa using (tendsto_const_nhds.mul htend).mul_const ‖coeff f 1‖
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k => ?_)
    have hk0 : (0 : ℝ) < (1 : ℝ) - 1 / ((k : ℝ) + 2) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hk1 : (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact hbound_r _ hk0 hk1
  exact le_trans hlim (n_mul_coeff_one_le_goodmanBound f hp1 hpn)
