import OMAStatements.S_mo_353795_c2
import Mathlib

namespace P353795
open Filter MeasureTheory Topology OMA.S_mo_353795_c2

private lemma s_cont (c : ℝ) {z : ℂ} (hz : 0 < z.re) : ContinuousAt (s c) z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  have hG : ContinuousAt Complex.Gamma z := by
    refine (Complex.differentiableAt_Gamma z fun m hm => ?_).continuousAt
    rw [hm] at hz
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp at hz
    linarith
  unfold s
  exact (Complex.continuous_sin.continuousAt.comp
    ((continuousAt_const.mul hG).div continuousAt_id h0)).pow 2

private lemma ω_cont (c : ℝ) {z : ℂ} (hz : 0 < z.re) : ContinuousAt (ω c) z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  unfold ω
  refine Complex.continuous_ofReal.continuousAt.comp ?_
  have h1 : ContinuousAt (fun z : ℂ => ‖z‖) z := continuous_norm.continuousAt
  have h2 : ContinuousAt (fun z : ℂ => |z.im|) z := Complex.continuous_im.abs.continuousAt
  refine ((continuousAt_const.add (continuousAt_const.div h1 (by simpa using h0))).div
    ((continuousAt_const.add (h1.mul h2)).mul (continuousAt_const.add (s_cont c hz).norm)) ?_)
  positivity

private lemma F_cont (c : ℝ) {z : ℂ} (hz : 0 < z.re) : ContinuousAt (F c) z :=
  (ω_cont c hz).mul (s_cont c hz)

private lemma F_bound (c : ℝ) (z : ℂ) : ‖F c z‖ ≤ (2 + 2 / ‖z‖) / (1 + ‖z‖ * |z.im|) := by
  unfold F ω
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← div_div, div_mul_eq_mul_div]
  rw [div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

private lemma F_bound' (c : ℝ) (z : ℂ) (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) (h1 : z.re = x)
    (h2 : |z.im| = y) : ‖F c z‖ ≤ 4 / (1 + x * y) := by
  refine (F_bound c z).trans ?_
  have hz : x ≤ ‖z‖ := by rw [← h1]; exact Complex.re_le_norm z
  rw [h2]
  have : 2 / ‖z‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
  have := mul_le_mul_of_nonneg_right hz hy
  linarith

private lemma lim (c : ℝ) (x : ℝ) (g : ℝ → ℂ) (hg : ∀ y, |(g y).im| = |y|) :
    Tendsto (fun y : ℝ => ‖F c (g y)‖ * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by
  have he : Tendsto (fun y : ℝ => 4 * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 4 * 0 by simp]
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul 4
    exact tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ he
  filter_upwards [eventually_ge_atTop 1] with y hy
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (F_bound c _).trans ?_
  have h1 : |y| ≤ ‖g y‖ := by rw [← hg]; exact Complex.abs_im_le_norm _
  rw [abs_of_nonneg (by linarith)] at h1
  have h2 : 2 / ‖g y‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ ‖g y‖ * |(g y).im| := by positivity
  linarith

private lemma dom (x y : ℝ) (hx : 1 ≤ x) (hy : 0 < y) :
    8 / (1 + x * y) ≤ 4 / √x * y ^ ((1/2 : ℝ) - 1) := by
  have hsx : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  have e : y ^ ((1/2 : ℝ) - 1) = 1 / √y := by
    rw [Real.rpow_sub_one hy.ne', ← Real.sqrt_eq_rpow, div_eq_div_iff hy.ne' hsy.ne', one_mul,
      Real.mul_self_sqrt hy.le]
  rw [e, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := Real.mul_self_sqrt (show 0 ≤ x by linarith)
  have h2 := Real.mul_self_sqrt hy.le
  have : x * y = (√x * √y) * (√x * √y) := by
    calc x * y = (√x * √x) * (√y * √y) := by rw [h1, h2]
      _ = _ := by ring
  rw [this]
  nlinarith [sq_nonneg (√x * √y - 1)]

private lemma gam : IntegrableOn (fun y : ℝ => y ^ ((1/2 : ℝ) - 1) * Real.exp (-(2 * Real.pi * y)))
      (Set.Ioi 0) ∧
    ∫ y in Set.Ioi (0:ℝ), y ^ ((1/2 : ℝ) - 1) * Real.exp (-(2 * Real.pi * y)) ≤ 3 / 4 := by
  have hv := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (r := 2 * Real.pi) (by norm_num)
    (by positivity)
  have hpos : 0 < (1 / (2 * Real.pi)) ^ (1/2 : ℝ) * Real.Gamma (1/2) := by
    have := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/2 by norm_num)
    positivity
  constructor
  · by_contra h
    rw [integral_undef h] at hv
    linarith
  · rw [hv, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have : 1 / (2 * Real.pi) * Real.pi = 1/2 := by field_simp
    rw [this, Real.sqrt_le_left (by norm_num)]
    norm_num

private lemma fin (c x : ℝ) (hx : 1 ≤ x) :
    IntegrableOn (fun y : ℝ => ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
          * Real.exp (-2 * Real.pi * y)) (Set.Ioi 0) ∧
        ∫ y in Set.Ioi (0 : ℝ), ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
          * Real.exp (-2 * Real.pi * y) ≤ 3 / √x := by
  obtain ⟨g1, g2⟩ := gam
  have hsx : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have hbd : ∀ y ∈ Set.Ioi (0:ℝ), ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
      * Real.exp (-2 * Real.pi * y) ≤
      4 / √x * (y ^ ((1/2 : ℝ) - 1) * Real.exp (-(2 * Real.pi * y))) := by
    intro y hy
    have hy' : 0 < y := hy
    rw [← mul_assoc, show -2 * Real.pi * y = -(2 * Real.pi * y) by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine le_trans ?_ (dom x y hx hy')
    have a1 := F_bound' c (x + y * Complex.I) x y hx hy'.le (by simp) (by simp [abs_of_pos hy'])
    have a2 := F_bound' c (x - y * Complex.I) x y hx hy'.le (by simp) (by simp [abs_of_pos hy'])
    calc _ ≤ 4 / (1 + x * y) + 4 / (1 + x * y) := (norm_sub_le _ _).trans (add_le_add a1 a2)
      _ = _ := by ring
  have hc : Continuous (fun y : ℝ => ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
      * Real.exp (-2 * Real.pi * y)) := by
    refine ((Continuous.sub ?_ ?_).norm).mul (by fun_prop)
    · rw [continuous_iff_continuousAt]
      intro y
      exact ContinuousAt.comp (f := fun y : ℝ => (x + y * Complex.I : ℂ))
        (F_cont c (by simp; linarith)) (by fun_prop)
    · rw [continuous_iff_continuousAt]
      intro y
      exact ContinuousAt.comp (f := fun y : ℝ => (x - y * Complex.I : ℂ))
        (F_cont c (by simp; linarith)) (by fun_prop)
  have hi : IntegrableOn (fun y : ℝ => ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
          * Real.exp (-2 * Real.pi * y)) (Set.Ioi 0) := by
    refine Integrable.mono' (g1.const_mul (4 / √x)) hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbd y hy
  refine ⟨hi, ?_⟩
  refine (setIntegral_mono_on hi (g1.const_mul (4 / √x)) measurableSet_Ioi hbd).trans ?_
  rw [integral_const_mul]
  calc _ ≤ 4 / √x * (3 / 4) := mul_le_mul_of_nonneg_left g2 (by positivity)
    _ = _ := by ring

end P353795

theorem OMA.solution : type_of% @OMA.S_mo_353795_c2.main := by
  open OMA.S_mo_353795_c2 P353795 Filter in
  intro c
  refine ⟨fun z hz => (ω_cont c hz).continuousWithinAt, ?_, ?_, fun x hx => fin c x hx, ?_⟩
  · intro x
    refine ⟨Complex.ofReal_im _, ?_⟩
    unfold ω
    rw [Complex.ofReal_re]
    have hs : ‖s c x‖ ≤ 1 := by
      have : s c x = ((Real.sin (c * Real.Gamma x / x) ^ 2 : ℝ) : ℂ) := by
        unfold s
        rw [Complex.Gamma_ofReal]
        push_cast
        rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.sin_sq_le_one _
    have h0 := norm_nonneg (s c x)
    rw [Complex.ofReal_im, abs_zero, mul_zero, add_zero, one_mul, lt_div_iff₀ (by positivity),
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 / x ≤ 1 / |x| := by
      rw [one_div, one_div, ← abs_inv]; exact le_abs_self _
    have h2 : 0 ≤ 1 / |x| := by positivity
    have h3 : 2 / |x| = 2 * (1 / |x|) := by ring
    rw [h3]
    calc 1 / x * (1 + ‖s c x‖) ≤ 1 / |x| * (1 + ‖s c x‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / |x| * 2 := mul_le_mul_of_nonneg_left (by linarith) h2
      _ < _ := by linarith
  · intro x
    exact ⟨lim c x _ fun y => by simp, lim c x _ fun y => by simp⟩
  · refine squeeze_zero' (Eventually.of_forall fun x =>
      MeasureTheory.integral_nonneg fun y => by positivity) ?_
      ((Real.tendsto_sqrt_atTop).const_div_atTop 3)
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact (fin c x hx).2
