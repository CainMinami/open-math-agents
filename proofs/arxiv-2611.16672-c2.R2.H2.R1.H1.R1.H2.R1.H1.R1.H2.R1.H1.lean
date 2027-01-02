import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step arxiv-2611.16672-c2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2611.16672-c2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @CainMinami

open Set Filter
open scoped Topology ContDiff

namespace OMA.P_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

private noncomputable def φ (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0

private noncomputable def f (t : ℝ) : ℝ := φ (Real.sqrt t) / Real.sqrt t

private noncomputable def a (t : ℝ) : ℝ := (Real.sqrt t)⁻¹
private noncomputable def b (t : ℝ) : ℝ := (1 - Real.sqrt t)⁻¹
private noncomputable def c (t : ℝ) : ℝ := Real.exp (-b t)

private noncomputable def M (i j k : ℕ) (t : ℝ) : ℝ :=
  a t ^ i * b t ^ j * c t ^ k * f t

private noncomputable def dM (i j k : ℕ) (t : ℝ) : ℝ :=
  (-(i : ℝ) / 2) * M (i + 2) j k t
    + ((j : ℝ) / 2) * M (i + 1) (j + 1) k t
    + (-(k : ℝ) / 2) * M (i + 1) (j + 2) k t
    + (1 / 2) * M (i + 3) j (k + 1) t
    + (1 / 2) * M (i + 2) (j + 2) (k + 1) t

private lemma f_of_nonpos {t : ℝ} (ht : t ≤ 0) : f t = 0 := by
  simp [f, Real.sqrt_eq_zero_of_nonpos ht]

private lemma M_of_nonpos (i j k : ℕ) {t : ℝ} (ht : t ≤ 0) : M i j k t = 0 := by
  simp [M, f_of_nonpos ht]

private lemma dM_of_nonpos (i j k : ℕ) {t : ℝ} (ht : t ≤ 0) : dM i j k t = 0 := by
  simp [dM, M_of_nonpos _ _ _ ht]

private lemma f_of_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f t = Real.exp (-(a t * c t)) := by
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs1 : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
  unfold f φ
  rw [if_pos ⟨hs0, hs1⟩, mul_div_cancel_left₀ _ hs0.ne']
  simp [a, b, c, div_eq_inv_mul]

private lemma f_eq_glue {t : ℝ} (ht : 0 < t) :
    f t = Real.exp (-(expNegInvGlue (1 - Real.sqrt t) / Real.sqrt t)) := by
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  by_cases ht1 : t < 1
  · have hs1 : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
    have h1s : 0 < 1 - Real.sqrt t := sub_pos.mpr hs1
    rw [f_of_Ioo ht ht1]
    simp [expNegInvGlue, not_le.mpr h1s, a, b, c, div_eq_inv_mul]
  · have ht1' : 1 ≤ t := not_lt.mp ht1
    have hs1 : 1 ≤ Real.sqrt t := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ht1'
    have h1s : 1 - Real.sqrt t ≤ 0 := sub_nonpos.mpr hs1
    unfold f φ
    rw [if_neg (fun h => not_lt_of_ge hs1 h.2), max_eq_left hs0.le, div_self hs0.ne']
    simp [expNegInvGlue.zero_of_nonpos h1s]

private lemma contDiffAt_f_of_pos {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ f t := by
  have hsqrt : ContDiffAt ℝ ∞ Real.sqrt t := Real.contDiffAt_sqrt ht.ne'
  have hglue : ContDiffAt ℝ ∞
      (fun x => Real.exp (-(expNegInvGlue (1 - Real.sqrt x) / Real.sqrt x))) t :=
    (((expNegInvGlue.contDiff.contDiffAt.comp t (contDiffAt_const.sub hsqrt)).div
      hsqrt (Real.sqrt_pos.mpr ht).ne').neg).exp
  refine hglue.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact f_eq_glue hx

private lemma contDiffAt_f_of_neg {t : ℝ} (ht : t < 0) : ContDiffAt ℝ ∞ f t := by
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact f_of_nonpos hx.le

private lemma tendsto_a_atTop : Tendsto a (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.mpr hx
  exact tendsto_inv_nhdsGT_zero.comp hsqrt

private lemma tendsto_M_zero (i j k : ℕ) : Tendsto (M i j k) (𝓝 0) (𝓝 0) := by
  let u : ℝ → ℝ := fun t =>
    if t ≤ 0 then 0
    else (2 : ℝ) ^ j * Real.exp (2 * i) *
      ((Real.exp (-2) * a t) ^ i * Real.exp (-(Real.exp (-2) * a t)))
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    refine tendsto_const_nhds.if ?_
    simp only [not_le]
    have h1 : Tendsto (fun t => Real.exp (-2) * a t) (𝓝[>] 0) atTop :=
      tendsto_a_atTop.const_mul_atTop (Real.exp_pos _)
    have h2 : Tendsto
        (fun t => (Real.exp (-2) * a t) ^ i * Real.exp (-(Real.exp (-2) * a t)))
        (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp h1
    change Tendsto
      (fun t => (2 : ℝ) ^ j * Real.exp (2 * i) *
        ((Real.exp (-2) * a t) ^ i * Real.exp (-(Real.exp (-2) * a t))))
      (𝓝[>] 0) (𝓝 0)
    simpa using h2.const_mul ((2 : ℝ) ^ j * Real.exp (2 * i))
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    have ht_lt : t < 1 / 4 := mem_Iio.mp ht
    by_cases ht0 : t ≤ 0
    · rw [M_of_nonpos _ _ _ ht0]
    · have ht0' : 0 < t := lt_of_not_ge ht0
      have ht1 : t < 1 := by linarith
      have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0'
      have hs1 : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
      have ha0 : 0 ≤ a t := inv_nonneg.mpr hs0.le
      have hb0 : 0 ≤ b t := inv_nonneg.mpr (sub_pos.mpr hs1).le
      have hc0 : 0 ≤ c t := (Real.exp_pos _).le
      have hf0 : 0 ≤ f t := by rw [f_of_Ioo ht0' ht1]; exact (Real.exp_pos _).le
      unfold M
      positivity
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    have ht_lt : t < 1 / 4 := mem_Iio.mp ht
    by_cases ht0 : t ≤ 0
    · simp [u, ht0, M_of_nonpos _ _ _ ht0]
    · have ht0' : 0 < t := lt_of_not_ge ht0
      have ht1 : t < 1 := by linarith
      have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0'
      have hs_half : Real.sqrt t < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
        linarith
      have h1s_gt : (1 / 2 : ℝ) < 1 - Real.sqrt t := by linarith
      have ha_pos : 0 < a t := inv_pos.mpr hs0
      have hb_pos : 0 < b t := inv_pos.mpr (by linarith)
      have hb_le : b t ≤ 2 := by
        unfold b
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hc_pos : 0 < c t := Real.exp_pos _
      have hc_le : c t ≤ 1 := by
        unfold c
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hc_ge : Real.exp (-2) ≤ c t := by
        unfold c
        exact Real.exp_le_exp.mpr (by linarith)
      have hf_le : f t ≤ Real.exp (-(Real.exp (-2) * a t)) := by
        rw [f_of_Ioo ht0' ht1]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hai : a t ^ i = Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i := by
        rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
        have hexp : (2 : ℝ) * i + (i : ℝ) * (-2) = 0 := by ring
        rw [hexp, Real.exp_zero, one_mul]
      have hbj : b t ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ hb_pos.le hb_le j
      have hck : c t ^ k ≤ 1 := pow_le_one₀ hc_pos.le hc_le
      simp only [u, not_le.mpr ht0', ite_false]
      unfold M
      rw [hai]
      calc
        Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i * b t ^ j * c t ^ k * f t
            ≤ Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i * (2 : ℝ) ^ j * 1 *
                Real.exp (-(Real.exp (-2) * a t)) := by
              have hA : 0 ≤ Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i := by positivity
              have h1 : Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i * b t ^ j ≤
                  Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i * (2 : ℝ) ^ j :=
                mul_le_mul_of_nonneg_left hbj hA
              have h2 : Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i * b t ^ j * c t ^ k ≤
                  Real.exp (2 * i) * (Real.exp (-2) * a t) ^ i * (2 : ℝ) ^ j * 1 :=
                mul_le_mul h1 hck (pow_nonneg hc_pos.le k) (by positivity)
              exact mul_le_mul h2 hf_le (by rw [f_of_Ioo ht0' ht1]; exact (Real.exp_pos _).le)
                (by positivity)
        _ = (2 : ℝ) ^ j * Real.exp (2 * i) *
              ((Real.exp (-2) * a t) ^ i * Real.exp (-(Real.exp (-2) * a t))) := by
              ring

private lemma mul_pow_pred_cube (n : ℕ) (x : ℝ) :
    (n : ℝ) * x ^ (n - 1) * x ^ 3 = (n : ℝ) * x ^ (n + 2) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma mul_pow_pred_sq (n : ℕ) (x : ℝ) :
    (n : ℝ) * x ^ (n - 1) * x ^ 2 = (n : ℝ) * x ^ (n + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma mul_pow_pred_self (n : ℕ) (x : ℝ) :
    (n : ℝ) * x ^ (n - 1) * x = (n : ℝ) * x ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma hasDerivAt_M (i j k : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (M i j k) (dM i j k x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [dM_of_nonpos _ _ _ hx0.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact M_of_nonpos _ _ _ hy.le
  · rw [dM_of_nonpos _ _ _ le_rfl, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_M_zero (i + 2) j k).mono_left inf_le_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, M_of_nonpos _ _ _ le_rfl, sub_zero, sub_zero]
    by_cases ht0 : t ≤ 0
    · simp [M_of_nonpos _ _ _ ht0]
    · have ht0' : 0 < t := lt_of_not_ge ht0
      have hsq : t⁻¹ = a t ^ 2 := by
        unfold a
        rw [inv_pow, Real.sq_sqrt ht0'.le]
      rw [div_eq_inv_mul, hsq]
      unfold M
      ring
  · have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hs1 : Real.sqrt x < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx)
    have h1s : 1 - Real.sqrt x ≠ 0 := (sub_pos.mpr hs1).ne'
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
      Real.hasDerivAt_sqrt hx0.ne'
    have ha : HasDerivAt a (-(1 / 2) * a x ^ 3) x := by
      refine (hsqrt.inv hs0.ne').congr_deriv ?_
      unfold a
      field_simp [hs0.ne']
    have hb : HasDerivAt b ((1 / 2) * a x * b x ^ 2) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).sub hsqrt).inv h1s).congr_deriv ?_
      simp only [Pi.sub_apply]
      unfold a b
      field_simp [hs0.ne', h1s]
      ring
    have hc : HasDerivAt c (-(1 / 2) * a x * b x ^ 2 * c x) x := by
      refine (hb.neg.exp).congr_deriv ?_
      simp only [Pi.neg_apply]
      unfold c
      ring
    have hf : HasDerivAt f (((1 / 2) * a x ^ 3 * c x + (1 / 2) * a x ^ 2 * b x ^ 2 * c x) * f x) x := by
      have heq : f =ᶠ[𝓝 x] fun t => Real.exp (-(a t * c t)) := by
        filter_upwards [Ioo_mem_nhds hx0 hx] with t ht
        exact f_of_Ioo ht.1 ht.2
      refine (((ha.mul hc).neg.exp).congr_of_eventuallyEq heq).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.mul_apply]
      rw [f_of_Ioo hx0 hx]
      ring
    have hM := (((ha.pow i).mul (hb.pow j)).mul (hc.pow k)).mul hf
    refine hM.congr_deriv ?_
    have h1 := mul_pow_pred_cube i (a x)
    have h2 := mul_pow_pred_sq j (b x)
    have h3 := mul_pow_pred_self k (c x)
    simp only [Pi.mul_apply, Pi.pow_apply, dM, M, pow_add] at h1 h2 h3 ⊢
    linear_combination
      -(1 / 2) * b x ^ j * c x ^ k * f x * h1
      + (1 / 2) * a x ^ i * a x * c x ^ k * f x * h2
      - (1 / 2) * a x ^ i * a x * b x ^ j * b x ^ 2 * f x * h3

private lemma contDiffOn_M : ∀ (m i j k : ℕ), ContDiffOn ℝ m (M i j k) (Iio 1)
  | 0, i, j, k =>
    contDiffOn_zero.mpr fun x hx => (hasDerivAt_M i j k hx).continuousAt.continuousWithinAt
  | m + 1, i, j, k => by
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun x hx => (hasDerivAt_M i j k hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hderiv : EqOn (deriv (M i j k)) (dM i j k) (Iio 1) :=
      fun x hx => (hasDerivAt_M i j k hx).deriv
    refine ContDiffOn.congr ?_ hderiv
    exact ((((contDiffOn_const.mul (contDiffOn_M m (i + 2) j k)).add
      (contDiffOn_const.mul (contDiffOn_M m (i + 1) (j + 1) k))).add
      (contDiffOn_const.mul (contDiffOn_M m (i + 1) (j + 2) k))).add
      (contDiffOn_const.mul (contDiffOn_M m (i + 3) j (k + 1)))).add
      (contDiffOn_const.mul (contDiffOn_M m (i + 2) (j + 2) (k + 1)))

private lemma contDiffAt_f_zero : ContDiffAt ℝ ∞ f 0 := by
  have h_on : ContDiffOn ℝ ∞ (M 0 0 0) (Iio 1) :=
    contDiffOn_infty.mpr fun m => contDiffOn_M m 0 0 0
  have hf_eq : f = M 0 0 0 := by
    funext t
    simp [M]
  rw [hf_eq]
  exact h_on.contDiffAt (Iio_mem_nhds zero_lt_one)

end OMA.P_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  change ContDiff ℝ ∞ OMA.P_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.f
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact OMA.P_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.contDiffAt_f_of_neg ht
  · exact OMA.P_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.contDiffAt_f_zero
  · exact OMA.P_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.contDiffAt_f_of_pos ht
