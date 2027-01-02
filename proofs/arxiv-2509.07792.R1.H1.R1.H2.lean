import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H2

open Complex Filter Topology Asymptotics

noncomputable def term (w : ℂ) : ℂ := log (w + 1) - log w - w⁻¹

noncomputable def R (s : ℂ) : ℂ := ∑' j : ℕ, term (s + j)

noncomputable def D (s : ℂ) : ℂ := digamma s - log s - R s

theorem re_pos_add_nat {s : ℂ} (hs : 0 < s.re) (j : ℕ) : 0 < (s + j).re := by
  simp
  positivity

theorem ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := by
  rintro rfl
  simp at hs
  linarith [m.cast_nonneg (α := ℝ)]

theorem norm_term_le {w : ℂ} (hw : 0 < w.re) (h2 : 2 ≤ ‖w‖) : ‖term w‖ ≤ (‖w‖ ^ 2)⁻¹ := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have h1 : 0 < (1 + w⁻¹).re := by
    rw [add_re, one_re, inv_re]
    have := normSq_pos.mpr hw0
    positivity
  have hz : ‖w⁻¹‖ ≤ 2⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ two_pos h2
  have h3 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hw))
  have h4 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl h1))
  have e : term w = log (1 + w⁻¹) - w⁻¹ := by
    rw [term, show w + 1 = w * (1 + w⁻¹) by field_simp,
      (log_mul_eq_add_log_iff hw0 (slitPlane_ne_zero (.inl h1))).mpr ⟨by linarith, by linarith⟩,
      add_sub_cancel_left]
  have hinv : (1 - ‖w⁻¹‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  rw [e]
  refine (norm_log_one_add_sub_self_le (by linarith)).trans ?_
  calc _ ≤ ‖w⁻¹‖ ^ 2 * 2 / 2 := by gcongr
    _ = _ := by rw [norm_inv, inv_pow, mul_div_cancel_right₀ _ two_ne_zero]

theorem differentiableAt_term {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ term w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  exact (((differentiableAt_id.add_const 1).clog (.inl (by simp; linarith))).sub
    (differentiableAt_id.clog (.inl hw))).sub (differentiableAt_inv hw0)

theorem norm_term_add_le {s : ℂ} (hs : 0 < s.re) {j : ℕ} (hj : 2 ≤ j) :
    ‖term (s + j)‖ ≤ ((j : ℝ) ^ 2)⁻¹ := by
  have h : (j : ℝ) ≤ ‖s + j‖ := le_trans (by simp [hs.le]) (re_le_norm (s + j))
  have hj2 : (2 : ℝ) ≤ j := mod_cast hj
  refine (norm_term_le (re_pos_add_nat hs j) (hj2.trans h)).trans ?_
  gcongr

theorem summable_term {s : ℂ} (hs : 0 < s.re) : Summable fun j : ℕ => term (s + j) :=
  .of_norm_bounded_eventually_nat (Real.summable_nat_pow_inv.mpr one_lt_two)
    ((eventually_ge_atTop 2).mono fun _ => norm_term_add_le hs)

theorem R_eq {s : ℂ} (hs : 0 < s.re) : R s = term s + R (s + 1) := by
  rw [R, (summable_term hs).tsum_eq_zero_add]
  simp [R, add_comm, add_left_comm]

theorem differentiableOn_R : DifferentiableOn ℂ R {s : ℂ | 0 < s.re} :=
  (tendstoUniformlyOn_tsum_nat_eventually (f := fun (j : ℕ) s => term (s + j)) (s := {s : ℂ | 0 < s.re})
    (Real.summable_nat_pow_inv.mpr one_lt_two)
    ((eventually_ge_atTop 2).mono fun _ hj _ hs => norm_term_add_le hs hj)).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ => .fun_sum fun j _ x hs =>
      ((differentiableAt_term (re_pos_add_nat hs j)).comp x (differentiableAt_id.add_const _)).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

theorem differentiableOn_digamma : DifferentiableOn ℂ digamma {s : ℂ | 0 < s.re} := by
  have hG : DifferentiableOn ℂ Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (differentiableAt_Gamma s (ne_neg_nat_of_re_pos hs)).differentiableWithinAt
  exact (hG.deriv (isOpen_lt continuous_const continuous_re)).div hG fun s hs =>
    Gamma_ne_zero (ne_neg_nat_of_re_pos hs)

theorem differentiableOn_D : DifferentiableOn ℂ D {s : ℂ | 0 < s.re} :=
  (differentiableOn_digamma.sub fun _ hs =>
    (differentiableAt_log (.inl hs)).differentiableWithinAt).sub differentiableOn_R

theorem D_add_one {s : ℂ} (hs : 0 < s.re) : D (s + 1) = D s := by
  rw [D, D, digamma_apply_add_one s (ne_neg_nat_of_re_pos hs), R_eq hs, term]
  ring

theorem norm_R_le {s : ℂ} (hs : 0 < s.re) (h2 : 2 ≤ ‖s‖) : ‖R s‖ ≤ 2 / (‖s‖ - 1) := by
  refine (norm_tsum_le_tsum_norm (summable_term hs).norm).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun n => ?_)
  refine (Finset.sum_le_sum (g := fun j : ℕ => 2 / (‖s‖ + j - 1) - 2 / (‖s‖ + (j + 1 : ℕ) - 1))
    fun j _ => ?_).trans ?_
  · have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have hsq : ‖s‖ ^ 2 + (j : ℝ) ^ 2 ≤ ‖s + j‖ ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]
      nlinarith
    refine (norm_term_le (re_pos_add_nat hs j) (by nlinarith [norm_nonneg (s + j)])).trans ?_
    rw [Nat.cast_succ, div_sub_div _ _ (by linarith) (by linarith), inv_eq_one_div,
      div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [sq_nonneg (‖s‖ - j)]
  · rw [Finset.sum_range_sub' (fun j : ℕ => 2 / (‖s‖ + j - 1))]
    have : 0 ≤ 2 / (‖s‖ + n - 1) := div_nonneg two_pos.le (by linarith [n.cast_nonneg (α := ℝ)])
    simpa using this

theorem norm_D_real_le {a : ℝ} (ha : 2 ≤ a) : ‖D a‖ ≤ 3 / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hΓ : ∀ y : ℝ, 0 < y → Real.log (Real.Gamma (y + 1)) - Real.log (Real.Gamma y) = Real.log y :=
    fun y hy => by
      rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_sub_cancel_right]
  have hd := (Real.differentiableAt_Gamma fun m => by
    linarith [m.cast_nonneg (α := ℝ)] : DifferentiableAt ℝ Real.Gamma a).hasDerivAt
  have hf := hd.log (Real.Gamma_pos_of_pos ha0).ne'
  have hup := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (y := a + 1) ha0 (by simp; linarith) (by linarith) hf
  have hlo := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (x := a - 1) ha1 ha0 (by linarith) hf
  simp only [slope_def_field, Function.comp_apply, add_sub_cancel_left, sub_sub_cancel, div_one, hΓ a ha0] at hup hlo
  have h := hΓ _ ha1
  rw [sub_add_cancel] at h
  rw [h] at hlo
  have h1 := (differentiableAt_Gamma _ (ne_neg_nat_of_re_pos (s := a) (by simpa))).hasDerivAt.comp_ofReal
  simp only [Gamma_ofReal] at h1
  have h2 := norm_R_le (s := a) (by simpa) (by rw [norm_real, Real.norm_of_nonneg ha0.le]; exact ha)
  rw [norm_real, Real.norm_of_nonneg ha0.le] at h2
  have h3 : ‖digamma a - log a‖ ≤ 1 / (a - 1) := by
    rw [digamma_def, logDeriv_apply, h1.unique hd.ofReal_comp, Gamma_ofReal, ← ofReal_div, ← ofReal_log ha0.le,
      ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    have hl : Real.log a - Real.log (a - 1) ≤ 1 / (a - 1) := by
      rw [← Real.log_div ha0.ne' ha1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos ha0 ha1)).trans_eq ?_
      field_simp
      ring
    have : 0 < 1 / (a - 1) := by positivity
    constructor <;> linarith
  refine (norm_sub_le _ _).trans ((add_le_add h3 h2).trans_eq ?_)
  ring

theorem D_eq_zero_real {x : ℝ} (hx : 0 < x) : D x = 0 := by
  have hD : ∀ n : ℕ, D (x + n) = D x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, D_add_one (re_pos_add_nat (by simpa) n), ih]
  refine norm_le_zero_iff.mp (ge_of_tendsto (x := atTop) (f := fun n : ℕ => 3 / (x + n - 1))
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1)
      (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop))) ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  rw [← hD n, ← ofReal_natCast, ← ofReal_add]
  exact norm_D_real_le (by linarith)

theorem D_eq_zero {s : ℂ} (hs : 0 < s.re) : D s = 0 := by
  refine (differentiableOn_D.analyticOnNhd (isOpen_lt continuous_const continuous_re)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (show 0 < (1 : ℂ).re by simp) ?_ hs
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => by simpa using ht
  exact ht.frequently (((eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds).mono
    fun _ => D_eq_zero_real).frequently

theorem digamma_re_sub_log_le {y : ℝ} (hy : 2 ≤ y) {s : ℂ} (hre : s.re = 1 / 4) (him : s.im = y) :
    |(digamma s).re - Real.log y| ≤ 5 / y := by
  have hre0 : 0 < s.re := by norm_num [hre]
  have hy0 : 0 < y := by linarith
  have hny : y ≤ ‖s‖ := by simpa [him, abs_of_pos hy0] using abs_im_le_norm s
  have hns : ‖s‖ ≤ 1 / 4 + y := by
    refine (norm_le_abs_re_add_abs_im s).trans_eq ?_
    rw [hre, him, abs_of_pos hy0]
    norm_num
  have hψ : digamma s = log s + R s := by
    have := D_eq_zero hre0
    rwa [D, sub_sub, sub_eq_zero] at this
  have hR := abs_le.mp ((abs_re_le_norm _).trans (norm_R_le hre0 (by linarith)))
  have h2 : 2 / (‖s‖ - 1) ≤ 4 / y := by
    rw [div_le_div_iff₀ (by linarith) hy0]
    linarith
  have hl1 := Real.log_le_log hy0 hny
  have hl2 : Real.log ‖s‖ - Real.log y ≤ 1 / y := by
    rw [← Real.log_div (by linarith) hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hy0)).trans ?_
    rw [div_sub_one hy0.ne']
    gcongr
    linarith
  rw [hψ, add_re, log_re, abs_le]
  have e5 : 5 / y = 4 / y + 1 / y := by ring
  constructor <;> linarith [hR.1, hR.2]

theorem stirling_theta : OMA.R_arxiv_2509_07792_R1_H1_R1.H2 := by
  have hφc : Continuous fun t : ℝ => (digamma (1 / 4 + t / 2 * I)).re :=
    continuous_re.comp (differentiableOn_digamma.continuousOn.comp_continuous (by fun_prop) fun t => by simp)
  have h1 : (fun T => ∫ t in (4 : ℝ)..T, ((digamma (1 / 4 + t / 2 * I)).re - Real.log (t / 2)))
      =O[atTop] Real.log := by
    refine IsBigO.of_bound 10 ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 10 * t⁻¹) hT (.of_forall fun t ht =>
      (digamma_re_sub_log_le (y := t / 2) (by linarith [ht.1]) (by simp) (by simp)).trans_eq (by ring))
      ((intervalIntegrable_inv_iff.mpr
        (.inr (Set.notMem_uIcc_of_lt four_pos (by linarith)))).const_mul 10)).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos four_pos (by linarith),
      Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    gcongr
    linarith
  refine ((Real.isLittleO_const_log_atTop (c := (∫ t in (0 : ℝ)..4, (digamma (1 / 4 + t / 2 * I)).re) / 2 -
    2 * Real.log 2 + 2)).isBigO.add (h1.const_mul_left (1 / 2))).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  have h2 : IntervalIntegrable (fun t => Real.log (t / 2)) MeasureTheory.volume 4 T :=
    ((continuousOn_id.div_const 2).log fun t ht => by
      rw [Set.uIcc_of_le hT] at ht
      exact (div_pos (four_pos.trans_le ht.1) two_pos).ne').intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφc.intervalIntegrable 0 4) (hφc.intervalIntegrable 4 T),
    intervalIntegral.integral_sub (hφc.intervalIntegrable _ _) h2,
    intervalIntegral.integral_comp_div (fun x => Real.log x) two_ne_zero, integral_log, smul_eq_mul,
    show (4 : ℝ) / 2 = 2 by norm_num, ← div_div, Real.log_div (by positivity) Real.pi_ne_zero]
  ring

end OMA.P_arxiv_2509_07792_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H2 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H2.stirling_theta
