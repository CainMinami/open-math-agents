import OMAStatements.S_mo_340080_c2

open Filter Topology
namespace OMA.S_mo_340080_c2

private noncomputable def bump (a : ℝ) (z : ℂ) :=
  Complex.sin ((a : ℂ) * z) ^ 2 * Complex.exp (-(z ^ 4))

private lemma even_bump (a : ℝ) (z : ℂ) : bump a (-z) = bump a z := by
  simp [bump, Complex.sin_neg, Even.neg_pow (by decide : Even 4)]

private lemma real_bump (a x : ℝ) :
    bump a x = ((Real.sin (a * x) ^ 2 * Real.exp (-(x ^ 4)) : ℝ) : ℂ) := by
  simp [bump]

private lemma quartic (a t : ℝ) (h : 2 * |a| + 1 ≤ t) :
    2 * (|a| * t) - t ^ 4 ≤ -t := by
  have ht : 1 ≤ t := by linarith [abs_nonneg a]
  have h₂ : t ≤ t ^ 2 := by nlinarith
  have h₄ : t ^ 2 ≤ t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ t by linarith)]

private lemma sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h (w : ℂ) : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_le_exp_norm (w * Complex.I)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have hn := h (-z)
  rw [norm_neg] at hn
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I)), h z]

private lemma decay (a : ℝ) (z : ℝ → ℂ) (l : Filter ℝ)
    (hl : Tendsto abs l atTop) (hz : ∀ t, ‖z t‖ = |t|)
    (hp : ∀ t, z t ^ 4 = ((t ^ 4 : ℝ) : ℂ)) :
    Tendsto (fun t => ‖bump a (z t)‖) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl)
  filter_upwards [hl.eventually (eventually_ge_atTop (2 * |a| + 1))] with t ht
  change ‖bump a (z t)‖ ≤ Real.exp (-|t|)
  rw [bump, norm_mul, norm_pow, Complex.norm_exp, hp, Complex.neg_re, Complex.ofReal_re]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (sin_bound _) 2) (Real.exp_pos _).le) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, sq, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  have h := quartic a |t| ht
  rw [Even.pow_abs (by decide : Even 4)] at h
  linarith

private lemma good (a : ℝ) : perturbation (bump a) := by
  have hd : Differentiable ℂ (bump a) := by
    unfold bump
    fun_prop
  have hr : Tendsto (fun x : ℝ => ‖bump a x‖) atTop (𝓝 0) :=
    decay a (fun x => x) atTop tendsto_abs_atTop_atTop
      (by simp) (by simp)
  have hi : Tendsto (fun y : ℝ => ‖bump a (y * Complex.I)‖)
      (comap abs atTop) (𝓝 0) :=
    decay a (fun y => y * Complex.I) _ tendsto_comap
      (by simp) (by simp [mul_pow, Complex.I_pow_four])
  have hk (F : ℂ → ℂ) : kernel (F + bump a) = kernel F := by
    funext x
    simp only [kernel, Pi.add_apply, even_bump, add_sub_add_right_eq_sub]
  refine ⟨hd, hr, hi, hk, ?_⟩
  rintro F ⟨hf, hz, hre, hg, hy, hint, hval⟩
  unfold admissible
  rw [hk]
  refine ⟨hf.add hd, by simp [hz, bump], ?_, ?_, ?_, hint, hval⟩
  · intro x
    rw [Pi.add_apply, Complex.add_im, hre, real_bump, Complex.ofReal_im, zero_add]
  · have ht : Tendsto (fun x : ℝ => (bump a x).re) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero, Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => Complex.abs_re_le_norm _) hr
    have hm := hg.mul (Real.continuous_exp.continuousAt.tendsto.comp ht)
    simp only [Function.comp_def, Real.exp_zero, mul_one] at hm
    simp only [Pi.add_apply, Complex.add_re, Real.exp_add, mul_div_right_comm]
    exact hm
  · have hu := hy.add hi
    rw [zero_add] at hu
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hu
    rw [Pi.add_apply]
    refine le_trans (div_le_div_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le) ?_
    rw [add_div]
    exact add_le_add le_rfl (div_le_self (norm_nonneg _) (Real.one_le_exp (by positivity)))

end OMA.S_mo_340080_c2

open OMA.S_mo_340080_c2

theorem OMA.solution : type_of% @OMA.S_mo_340080_c2.main := by
  have hv (n : ℤ) : bump Real.pi n = 0 := by
    simp [bump, mul_comm (Real.pi : ℂ) (n : ℂ), Complex.sin_int_mul_pi]
  constructor
  · refine ⟨bump Real.pi, good _, ?_, hv, ?_⟩
    · rw [bump, ← mul_div_assoc, mul_one, Complex.sin_pi_div_two]
      simp [Complex.exp_ne_zero]
    · intro F h n
      have hn := hv ((n : ℤ) + 1)
      push_cast at hn
      rw [Pi.add_apply, hn, add_zero, h n]
  · refine ⟨bump (Real.pi / 2), good _, ?_⟩
    simp [bump, Complex.sin_pi_div_two, Complex.exp_ne_zero]
