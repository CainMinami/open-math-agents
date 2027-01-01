import OMAStatements.S_mo_112419_c2

open Complex MeasureTheory Set
noncomputable section

namespace TotientMellin

private def line (t : ℝ) : ℂ := ((3 : ℝ) : ℂ) + t * I

@[simp] private lemma line_re (t : ℝ) : (line t).re = 3 := by simp [line]
@[simp] private lemma line_im (t : ℝ) : (line t).im = t := by simp [line]
private lemma line_cont : Continuous line := by unfold line; fun_prop

-- 在向右平移两次后的直线上，Euler 积分给出一致界。
private lemma gamma_bound {s : ℂ} (hs : s.re = 5) :
    ‖Gamma s‖ ≤ ∫ x : ℝ in Ioi 0, Real.exp (-x) * x ^ (4 : ℝ) := by
  rw [Gamma_eq_integral (by linarith : 0 < s.re), GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, hs]
  norm_num

private lemma gamma_int : VerticalIntegrable Gamma 3 := by
  let C := ∫ x : ℝ in Ioi 0, Real.exp (-x) * x ^ (4 : ℝ)
  have hc : Continuous (fun t => Gamma (line t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine (continuousAt_Gamma (line t) ?_).comp line_cont.continuousAt
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  change Integrable (fun t => Gamma (line t))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have h0 : line t ≠ 0 := by intro h; simpa using congrArg Complex.re h
  have h1 : line t + 1 ≠ 0 := by intro h; have hh := congrArg Complex.re h; norm_num at hh
  have h : ‖Gamma (line t + 1 + 1)‖ ≤ C := gamma_bound (by simp; norm_num)
  rw [Gamma_add_one _ h1, Gamma_add_one _ h0, norm_mul, norm_mul, ← mul_assoc] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h
  have a := Complex.sq_norm (line t)
  have b := Complex.sq_norm (line t + 1)
  simp only [normSq_apply, add_re, add_im, one_re, one_im, line_re, line_im] at a b
  have hl : ‖line t‖ ≤ ‖line t + 1‖ := by nlinarith [norm_nonneg (line t + 1)]
  nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (line t))]

private lemma inv_gamma {x : ℝ} (hx : 0 < x) :
    mellinInv 3 Gamma x = ↑(Real.exp (-x)) := by
  have he : ∀ t, Gamma (line t) = GammaIntegral (line t) :=
    fun t => Gamma_eq_integral (by simp)
  have hi : VerticalIntegrable GammaIntegral 3 := by
    change Integrable (fun t => GammaIntegral (line t))
    simp_rw [← he]
    exact gamma_int
  have eq : mellinInv 3 Gamma x = mellinInv 3 GammaIntegral x := by
    unfold mellinInv
    simp_rw [show ∀ t : ℝ, Gamma (↑(3 : ℝ) + ↑t * I) =
      GammaIntegral (↑(3 : ℝ) + ↑t * I) from he]
  rw [eq, GammaIntegral_eq_mellin]
  apply mellinInv_mellin_eq _ _ hx
  · simpa only [MellinConvergent, smul_eq_mul, mul_comm] using
      GammaIntegral_convergent (s := ((3 : ℝ) : ℂ)) (by norm_num)
  · rwa [← GammaIntegral_eq_mellin]
  · fun_prop

private def N (n : ℕ) : ℂ := n
private def phi (n : ℕ) : ℂ := n.totient

private lemma shift {s : ℂ} (hs : s.re = 3) :
    LSeriesHasSum N s (riemannZeta (s - 1)) := by
  have ht : LSeries.term N s = LSeries.term 1 (s - 1) := by
    funext n
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      cpow_sub _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0), cpow_one]
    simp [N, div_div_eq_mul_div]
  rw [LSeriesHasSum, ht]
  exact LSeriesHasSum_one (by simp [hs]; norm_num)

private lemma phi_series (s : ℂ) (hs : s.re = 3) :
    LSeriesHasSum phi s (riemannZeta (s - 1) / riemannZeta s) := by
  have hp : LSeriesSummable phi s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) (by linarith) ⟨1, fun n _ => ?_⟩
    norm_num [phi]
    exact Nat.totient_le n
  have he : LSeries.convolution phi 1 = N := by
    funext n
    rw [LSeries.convolution_def]
    simp only [Pi.one_apply, mul_one, phi, N]
    rw [Nat.sum_divisorsAntidiagonal (fun i _ => (i.totient : ℂ))]
    rw [← Nat.cast_sum, Nat.sum_totient]
  have h1 : 1 < s.re := by linarith
  have hm := hp.LSeriesHasSum.convolution (LSeriesHasSum_one h1)
  rw [he] at hm
  refine LSeriesHasSum_iff.mpr ⟨hp, (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h1)).mpr ?_⟩
  exact hm.LSeries_eq.symm.trans (shift hs).LSeries_eq

private lemma term_cont (a : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t => LSeries.term a (line t) n) := by
  by_cases hn : n = 0
  · simp [hn]; exact continuous_const
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
  exact continuous_const.mul (line_cont.neg.const_cpow (Or.inl h))

private lemma term_norm (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term a (line t) n‖ = ‖LSeries.term a 3 n‖ := by
  simp [LSeries.norm_term_eq]

variable {F G : ℂ → ℂ} {a : ℕ → ℂ}

-- 绝对收敛的 Dirichlet 级数在竖线上一致有界。
private lemma product_int (hF : VerticalIntegrable F 3)
    (ha : ∀ s : ℂ, s.re = 3 → LSeriesHasSum a s (G s)) :
    VerticalIntegrable (fun s => F s * G s) 3 := by
  have he : ∀ t, G (line t) = ∑' n, LSeries.term a (line t) n :=
    fun t => (ha _ (line_re t)).LSeries_eq.symm
  have hm : Measurable (fun t => G (line t)) := by
    simp_rw [he]
    exact Measurable.tsum fun n => (term_cont a n).measurable
  change Integrable (fun t => F (line t)) at hF
  change Integrable (fun t => F (line t) * G (line t))
  refine (hF.norm.mul_const (∑' n, ‖LSeries.term a 3 n‖)).mono'
    (hF.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, he]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_tsum_le_tsum_norm (ha _ (line_re t)).summable.norm).trans_eq
    (tsum_congr fun n => term_norm a n t)

private lemma kernel_int (hF : VerticalIntegrable F 3) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t => (x : ℂ) ^ (-line t) * F (line t)) := by
  change Integrable (fun t => F (line t)) at hF
  have hc : Continuous (fun t => (x : ℂ) ^ (-line t)) :=
    line_cont.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  refine (hF.norm.const_mul (x ^ (-3 : ℝ))).mono'
    (hc.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, line_re]

-- 先在积分号内展开 Dirichlet 级数，再用绝对可积性逐项反演。
private lemma expand (hF : VerticalIntegrable F 3)
    (ha : ∀ s : ℂ, s.re = 3 → LSeriesHasSum a s (G s)) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => a (n + 1) * mellinInv 3 F (x * (n + 1 : ℕ)))
      (mellinInv 3 (fun s => F s * G s) x) := by
  let K := fun t => (x : ℂ) ^ (-line t) * F (line t)
  let H := fun (n : ℕ) (t : ℝ) => LSeries.term a (line t) n * K t
  have hk : Integrable K := kernel_int hF hx
  have hn : ∀ n t, ‖H n t‖ = ‖LSeries.term a 3 n‖ * ‖K t‖ := by
    intro n t
    unfold H; rw [norm_mul, term_norm]
  have hi : ∀ n, Integrable (H n) := by
    intro n
    refine (hk.norm.const_mul ‖LSeries.term a 3 n‖).mono'
      ((term_cont a n).aestronglyMeasurable.mul hk.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => (hn n t).le)
  have hs : Summable (fun n => ∫ t, ‖H n t‖) := by
    simp_rw [hn, integral_const_mul]
    exact (ha 3 (by norm_num)).summable.norm.mul_right _
  have he : ∀ t, (∑' n, H n t) = (x : ℂ) ^ (-line t) * (F (line t) * G (line t)) := by
    intro t
    dsimp only [H, K]
    rw [tsum_mul_right, (ha _ (line_re t)).tsum_eq]
    ring
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_integral_of_summable_integral_norm hi hs)
  have hz : (∫ t, H 0 t) = 0 := by simp [H]
  simp only [Finset.sum_range_one, hz, sub_zero, he] at h
  have h' := h.const_smul (1 / (2 * Real.pi))
  simp only [mellinInv, smul_eq_mul]
  refine h'.congr_fun (fun n => ?_)
  have hn' : n + 1 ≠ 0 := Nat.succ_ne_zero n
  dsimp only [H, K]
  rw [mul_smul_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [LSeries.term_of_ne_zero hn', ofReal_mul,
    mul_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg _), ofReal_natCast,
    div_eq_mul_inv, ← cpow_neg]
  unfold line
  ring

private def diff (s : ℂ) := riemannZeta (s - 1) - riemannZeta s

private lemma diff_series (s : ℂ) (hs : s.re = 3) :
    LSeriesHasSum (N - 1) s (diff s) :=
  (shift hs).sub (LSeriesHasSum_one (by linarith))

-- 系数 k - 1 给出平方分母。
private lemma inv_diff {x : ℝ} (hx : 0 < x) :
    mellinInv 3 (fun s => Gamma s * diff s) x = 1 / ((Real.exp x : ℂ) - 1) ^ 2 := by
  let r : ℂ := ↑(Real.exp (-x))
  have hr : ‖r‖ < 1 := by
    unfold r
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have h := expand gamma_int diff_series hx
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_right r
  refine (h.unique (hg.congr_fun (fun n => ?_))).trans ?_
  · rw [inv_gamma (by positivity), ← neg_mul]
    rw [mul_comm (-x), Real.exp_nat_mul, ofReal_pow, pow_succ]
    simp only [Pi.sub_apply, Pi.one_apply, N, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    dsimp only [r]
    ring
  · have he : (Real.exp x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hd : (Real.exp x : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Real.one_lt_exp_iff.mpr hx).ne')
    dsimp only [r]
    rw [Real.exp_neg, ofReal_inv]
    have hi : 1 - (Real.exp x : ℂ)⁻¹ ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
      exact sub_ne_zero.mp hd
    field_simp
    <;> ring

end TotientMellin

open TotientMellin

theorem OMA.solution : type_of% @OMA.S_mo_112419_c2.main := by
  have h := product_int gamma_int diff_series
  refine ⟨product_int h phi_series, ?_⟩
  have hx : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (expand h phi_series hx).congr_fun (fun n => ?_)
  rw [inv_diff (by positivity), mul_comm (Real.log 2), Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), ofReal_pow, ofReal_ofNat]
  simp [phi, div_eq_mul_inv]
