import OMAStatements.S_mo_47197_c2
import Mathlib

namespace OMA_Helpers

open Complex MeasureTheory Filter Topology

noncomputable def c (n : ℕ) : ℝ := Ring.choose (1 / 2 + n - 1 : ℝ) n

noncomputable def E (α β x : ℝ) : ℂ := cexp (-(α : ℂ) * (x : ℂ) ^ 2 - I * β * x)

noncomputable def g (h x : ℝ) : ℝ := Real.sqrt (h / (Real.exp (h * (1 + x ^ 2)) - 1))

lemma binom (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n => c n * r ^ n) (1 / Real.sqrt (1 - r)) := by
  have H := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := r)
    (by simp [enorm_eq_nnnorm, abs_of_nonneg h0]; rw [← NNReal.coe_lt_coe]; simpa [abs_of_nonneg h0] using h1)
  simp only [zero_add, ← Real.sqrt_eq_rpow] at H
  refine H.congr_fun fun n => ?_
  simp [c, mul_comm]

lemma gsum (h x : ℝ) (hh : 0 < h) :
    HasSum (fun n : ℕ => Real.sqrt h * c n * Real.exp (-(h * (n + 1 / 2)) * (1 + x ^ 2))) (g h x) := by
  have hs : 0 < h * (1 + x ^ 2) := by positivity
  have h1 : Real.exp (-(h * (1 + x ^ 2))) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have H := (binom _ (Real.exp_pos _).le h1).mul_left
    (Real.sqrt h * Real.exp (-(h * (1 + x ^ 2)) / 2))
  have ea : (fun n : ℕ => Real.sqrt h * c n * Real.exp (-(h * (n + 1 / 2)) * (1 + x ^ 2))) =
      fun n : ℕ => Real.sqrt h * Real.exp (-(h * (1 + x ^ 2)) / 2) *
        (c n * Real.exp (-(h * (1 + x ^ 2))) ^ n) := by
    funext n
    rw [← Real.exp_nat_mul]
    have : Real.exp (-(h * (n + 1 / 2)) * (1 + x ^ 2)) =
      Real.exp (-(h * (1 + x ^ 2)) / 2) * Real.exp (n * -(h * (1 + x ^ 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have eb : g h x = Real.sqrt h * Real.exp (-(h * (1 + x ^ 2)) / 2) *
      (1 / Real.sqrt (1 - Real.exp (-(h * (1 + x ^ 2))))) := by
    have e : h / (Real.exp (h * (1 + x ^ 2)) - 1) =
        h * (Real.exp (-(h * (1 + x ^ 2)) / 2)) ^ 2 / (1 - Real.exp (-(h * (1 + x ^ 2)))) := by
      rw [← Real.exp_nat_mul]
      have e2 : ((2 : ℕ) : ℝ) * (-(h * (1 + x ^ 2)) / 2) = -(h * (1 + x ^ 2)) := by push_cast; ring
      rw [e2]
      have h3 : 1 < Real.exp (h * (1 + x ^ 2)) := Real.one_lt_exp_iff.mpr hs
      rw [Real.exp_neg] at h1 ⊢
      have h4 : Real.exp (h * (1 + x ^ 2)) - 1 ≠ 0 := by linarith
      have h5 : Real.exp (h * (1 + x ^ 2)) ≠ 0 := by positivity
      field_simp
    unfold g
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_mul hh.le, Real.sqrt_sq (Real.exp_pos _).le]
    ring
  rw [ea, eb]
  exact H

lemma norm_E (α β x : ℝ) : ‖E α β x‖ = Real.exp (-α * x ^ 2) := by
  rw [E, Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

lemma cont_E (α β : ℝ) : Continuous (E α β) := by unfold E; fun_prop

lemma cont_g (h : ℝ) (hh : 0 < h) : Continuous (g h) := by
  unfold g
  refine Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro x
  have : 1 < Real.exp (h * (1 + x ^ 2)) := Real.one_lt_exp_iff.mpr (by positivity)
  linarith

noncomputable def F (α β h : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt h * c n * Real.exp (-(h * (n + 1 / 2)) * (1 + x ^ 2)) : ℝ) : ℂ) * E α β x

lemma F_eq (α β h : ℝ) (n : ℕ) (x : ℝ) : F α β h n x =
    (↑(Real.sqrt h * c n) : ℂ) * cexp (-((α + h * (n + 1 / 2) : ℝ) : ℂ) * (x : ℂ) ^ 2 +
      (-(I * β)) * x + (-((h * (n + 1 / 2) : ℝ) : ℂ))) := by
  rw [F, E, Complex.ofReal_mul _ (Real.exp _), Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma F_int (α β h : ℝ) (hα : 0 < α) (hh : 0 < h) (n : ℕ) : Integrable (F α β h n) := by
  rw [show F α β h n = _ from funext (F_eq α β h n)]
  refine (integrable_cexp_quadratic ?_ _ _).const_mul _
  rw [Complex.ofReal_re]; positivity

lemma F_integral (α β h : ℝ) (hα : 0 < α) (hh : 0 < h) (n : ℕ) :
    ∫ x, F α β h n x = OMA.S_mo_47197_c2.term α β h n := by
  rw [show F α β h n = _ from funext (F_eq α β h n), integral_const_mul,
    integral_cexp_quadratic (by rw [Complex.neg_re, Complex.ofReal_re]; simp only [Left.neg_neg_iff]; positivity)]
  simp only [OMA.S_mo_47197_c2.term, c, neg_neg]
  congr 3
  rw [neg_sq, mul_pow, I_sq, mul_neg, div_neg]
  ring

lemma exp_int (α : ℝ) (hα : 0 < α) : Integrable (fun x : ℝ => Real.exp (-α * x ^ 2)) :=
  integrable_exp_neg_mul_sq hα

lemma term_hasSum (α β h : ℝ) (hα : 0 < α) (hh : 0 < h) :
    HasSum (OMA.S_mo_47197_c2.term α β h) (∫ x, (g h x : ℂ) * E α β x) := by
  have hg0 := (gsum h 0 hh).summable.abs
  have bd : ∀ n x, ‖F α β h n x‖ ≤
      |Real.sqrt h * c n * Real.exp (-(h * (n + 1 / 2)) * (1 + 0 ^ 2))| * Real.exp (-α * x ^ 2) := by
    intro n x
    rw [F, norm_mul, norm_E, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul (Real.sqrt h * c n),
      Real.abs_exp, Real.abs_exp]
    gcongr ?_ * Real.exp ?_ * _
    have : 0 ≤ h * ((n : ℝ) + 1 / 2) := by positivity
    nlinarith [mul_nonneg this (sq_nonneg x)]
  have H := hasSum_integral_of_summable_integral_norm (F := F α β h) (F_int α β h hα hh) (by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      (hg0.mul_right (∫ x : ℝ, Real.exp (-α * x ^ 2)))
    rw [← integral_const_mul]
    exact integral_mono (F_int α β h hα hh n).norm ((exp_int α hα).const_mul _) (bd n))
  simp only [F_integral α β h hα hh] at H
  have e : (fun x => (g h x : ℂ) * E α β x) = fun x => ∑' n, F α β h n x := funext fun x =>
    ((Complex.hasSum_ofReal.mpr (gsum h x hh)).mul_right (E α β x)).tsum_eq.symm
  rw [e]
  exact H

lemma g_nonneg (h x : ℝ) : 0 ≤ g h x := Real.sqrt_nonneg _

lemma g_le (h x : ℝ) (hh : 0 < h) : g h x ≤ 1 / Real.sqrt (1 + x ^ 2) := by
  have e : 1 / Real.sqrt (1 + x ^ 2) = Real.sqrt (1 / (1 + x ^ 2)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [e]
  apply Real.sqrt_le_sqrt
  have h1 := Real.add_one_le_exp (h * (1 + x ^ 2))
  have hs : 0 < h * (1 + x ^ 2) := by positivity
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

lemma inv_le_one (x : ℝ) : 1 / Real.sqrt (1 + x ^ 2) ≤ 1 := by
  have : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  rw [div_le_one (by linarith)]; exact this

lemma g_half (h x : ℝ) (hh : 0 < h) : g h x ≤ g (h * (1 / 2)) x := by
  apply Real.sqrt_le_sqrt
  have hs : 0 < h * (1 / 2) * (1 + x ^ 2) := by positivity
  have h1 : 1 < Real.exp (h * (1 / 2) * (1 + x ^ 2)) := Real.one_lt_exp_iff.mpr hs
  have e : Real.exp (h * (1 + x ^ 2)) = Real.exp (h * (1 / 2) * (1 + x ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg hh.le (sq_nonneg (Real.exp (h * (1 / 2) * (1 + x ^ 2)) - 1))]

lemma pow_tendsto : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall fun k => by simp⟩

lemma g_tendsto (x : ℝ) :
    Tendsto (fun k : ℕ => g ((1 / 2 : ℝ) ^ k) x) atTop (𝓝 (1 / Real.sqrt (1 + x ^ 2))) := by
  have hd : HasDerivAt (fun h : ℝ => Real.exp (h * (1 + x ^ 2))) (1 + x ^ 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (1 + x ^ 2)).exp
    simpa using this
  have h1 := (hd.tendsto_slope_zero_right.comp pow_tendsto).inv₀ (by positivity)
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  rw [Real.sqrt_inv, ← one_div (Real.sqrt _)] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp, g, zero_add, zero_mul, Real.exp_zero, smul_eq_mul]
  congr 1
  rw [mul_inv, inv_inv]
  exact (div_eq_mul_inv _ _).symm

lemma gE_int (α β h : ℝ) (hα : 0 < α) (hh : 0 < h) : Integrable (fun x => (g h x : ℂ) * E α β x) := by
  refine (exp_int α hα).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_ofReal.comp (cont_g h hh)).mul (cont_E α β)).aestronglyMeasurable
  · rw [norm_mul, norm_E, Complex.norm_real, Real.norm_of_nonneg (g_nonneg _ _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((g_le h x hh).trans (inv_le_one x))

lemma gR_int (α h : ℝ) (hα : 0 < α) (hh : 0 < h) :
    Integrable (fun x => g h x * Real.exp (-α * x ^ 2)) := by
  have := (gE_int α 0 h hα hh).norm
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, norm_E, Complex.norm_real, Real.norm_of_nonneg (g_nonneg _ _)]

lemma target_int (α β : ℝ) (hα : 0 < α) : Integrable (OMA.S_mo_47197_c2.integrand α β) := by
  refine (exp_int α hα).mono' ?_ (Eventually.of_forall fun x => ?_)
  · apply Continuous.aestronglyMeasurable
    refine (Complex.continuous_ofReal.comp ?_).mul (cont_E α β)
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    positivity
  · change ‖((1 / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) * E α β x‖ ≤ _
    rw [norm_mul, norm_E, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one x)

lemma level_eq (α β : ℝ) (hα : 0 < α) (k : ℕ) :
    OMA.S_mo_47197_c2.level α β k = ∫ x, (g ((1 / 2 : ℝ) ^ k) x : ℂ) * E α β x :=
  (term_hasSum α β _ hα (by positivity)).tsum_eq

lemma level_tendsto (α β : ℝ) (hα : 0 < α) :
    Tendsto (OMA.S_mo_47197_c2.level α β) atTop (𝓝 (∫ x, OMA.S_mo_47197_c2.integrand α β x)) := by
  rw [show OMA.S_mo_47197_c2.level α β = _ from funext (level_eq α β hα)]
  refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (-α * x ^ 2))
    (fun k => (gE_int α β _ hα (by positivity)).aestronglyMeasurable) (exp_int α hα)
    (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, norm_E, Complex.norm_real, Real.norm_of_nonneg (g_nonneg _ _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((g_le _ x (by positivity)).trans (inv_le_one x))
  · exact ((Complex.continuous_ofReal.tendsto _).comp (g_tendsto x)).mul_const _

lemma diff_summable (α β : ℝ) (hα : 0 < α) :
    Summable (fun k => OMA.S_mo_47197_c2.level α β (k + 1) - OMA.S_mo_47197_c2.level α β k) := by
  set J : ℕ → ℝ := fun k => ∫ x, g ((1 / 2 : ℝ) ^ k) x * Real.exp (-α * x ^ 2) with hJ
  have hp : ∀ k : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ k := fun k => by positivity
  have key : ∀ k, ‖OMA.S_mo_47197_c2.level α β (k + 1) - OMA.S_mo_47197_c2.level α β k‖ ≤
      J (k + 1) - J k := by
    intro k
    rw [level_eq α β hα, level_eq α β hα, hJ]
    simp only
    rw [← integral_sub (gE_int α β _ hα (hp _)) (gE_int α β _ hα (hp _)),
      ← integral_sub (gR_int α _ hα (hp _)) (gR_int α _ hα (hp _))]
    refine norm_integral_le_of_norm_le ((gR_int α _ hα (hp _)).sub (gR_int α _ hα (hp _)))
      (Eventually.of_forall fun x => ?_)
    have := g_half ((1 / 2 : ℝ) ^ k) x (hp k)
    rw [← pow_succ] at this
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_E, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), sub_mul]
  refine Summable.of_norm_bounded (g := fun k => J (k + 1) - J k) ?_ key
  refine summable_of_sum_range_le (c := ∫ x : ℝ, Real.exp (-α * x ^ 2))
    (fun k => (norm_nonneg _).trans (key k)) fun n => ?_
  rw [Finset.sum_range_sub]
  have h0 : 0 ≤ J 0 := integral_nonneg fun x => mul_nonneg (g_nonneg _ _) (Real.exp_pos _).le
  have h1 : J n ≤ ∫ x : ℝ, Real.exp (-α * x ^ 2) :=
    integral_mono (gR_int α _ hα (hp _)) (exp_int α hα) fun x =>
      mul_le_of_le_one_left (Real.exp_pos _).le ((g_le _ x (hp n)).trans (inv_le_one x))
  linarith

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_47197_c2.main := by
  intro α β hα
  refine ⟨target_int α β hα, fun h hh => (term_hasSum α β h hα hh).summable,
    diff_summable α β hα, ?_⟩
  have h1 := (diff_summable α β hα).hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub] at h1
  have h2 := (level_tendsto α β hα).sub_const (OMA.S_mo_47197_c2.level α β 0)
  rw [tendsto_nhds_unique h1 h2]
  ring
