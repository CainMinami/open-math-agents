import OMAStatements.S_mo_141739_c2

open Complex MeasureTheory Filter Set
open scoped Topology

namespace PoleIntegral

private lemma factor (z : ℂ) : 1 + z ^ 2 = (z - I) * (z + I) := by
  rw [mul_comm (z - I), ← sq_sub_sq, I_sq]
  ring

private lemma entireSlope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
    Differentiable ℂ (dslope g a) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)

private lemma slopeMul (g : ℂ → ℂ) (a z : ℂ) :
    (z - a) * dslope g a z = g z - g a :=
  sub_smul_dslope g a z

private lemma extend (t : ℝ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z : ℂ, (1 + z ^ 2) * f z = cos (t * z) - cosh t := by
  let g : ℂ → ℂ := fun z => cos (t * z)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have h : dslope g I (-I) = 0 := by
    have e := slopeMul g I (-I)
    have hn : -I - I ≠ 0 := by
      intro he
      have := congrArg Complex.im he
      norm_num at this
    exact (mul_eq_zero.mp (e.trans (by simp [g]))).resolve_left hn
  refine ⟨dslope (dslope g I) (-I), entireSlope (entireSlope hg I) (-I), fun z => ?_⟩
  rw [factor, mul_assoc, ← sub_neg_eq_add z I, slopeMul, h, sub_zero, slopeMul]
  simp [g, cos_mul_I]

private lemma edge {H : ℂ → ℂ}
    (bound : ∀ z : ℂ, 0 ≤ z.im → ‖(1 + z ^ 2) * H z‖ ≤ 2)
    (a b : ℝ → ℝ) (p : ℝ → ℝ → ℂ)
    (len : ∀ R : ℝ, 2 ≤ R → |b R - a R| ≤ 2 * R)
    (hp : ∀ R : ℝ, 2 ≤ R → ∀ x ∈ uIoc (a R) (b R),
      0 ≤ (p R x).im ∧ R ≤ ‖p R x‖) :
    Tendsto (fun R => ∫ x in a R..b R, H (p R x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun R : ℝ => 8 * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
  have hpos : 0 < R := by linarith
  calc
    _ ≤ (4 / R ^ 2) * |b R - a R| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      obtain ⟨hy, hz⟩ := hp R hR x hx
      have hd : R ^ 2 / 2 ≤ ‖1 + (p R x) ^ 2‖ := by
        rw [add_comm]
        apply le_trans _ (norm_sub_le_norm_add _ _)
        rw [norm_pow, norm_one]
        nlinarith
      have hb := bound (p R x) hy
      rw [norm_mul] at hb
      rw [le_div_iff₀ (by positivity : 0 < R ^ 2)]
      linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (H (p R x)))]
    _ ≤ (4 / R ^ 2) * (2 * R) := mul_le_mul_of_nonneg_left (len R hR) (by positivity)
    _ = 8 * R⁻¹ := by field_simp; ring

/-- 上半平面内全纯且有二次衰减的函数沿实轴的积分为零。 -/
private lemma closeUpper {H : ℂ → ℂ}
    (hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ H z)
    (bound : ∀ z : ℂ, 0 ≤ z.im → ‖(1 + z ^ 2) * H z‖ ≤ 2)
    (hi : Integrable (fun x : ℝ => H x)) :
    (∫ x : ℝ, H x) = 0 := by
  have top := edge bound (fun R => -R) id (fun R x => x + R * I)
    (by intro R hR; simp only [id]; rw [abs_of_nonneg (by linarith)]; linarith)
    (by
      intro R hR x _
      have h : 0 ≤ R := by linarith
      exact ⟨by simpa, by simpa [abs_of_nonneg h] using abs_im_le_norm (x + R * I)⟩)
  have side (s : ℝ → ℝ) (hs : ∀ R : ℝ, 0 ≤ R → |s R| = R) :=
    edge bound (fun _ => 0) id (fun R y => s R + y * I)
      (by intro R hR; simp only [id, sub_zero]; rw [abs_of_nonneg (by linarith)]; linarith)
      (by
        intro R hR y hy
        have h : 0 ≤ R := by linarith
        rw [id, uIoc_of_le h] at hy
        exact ⟨by simpa using hy.1.le, by simpa [hs R h] using abs_re_le_norm (s R + y * I)⟩)
  have right := side id (fun _ h => abs_of_nonneg h)
  have left := side (fun R => -R) (fun _ h => (abs_neg _).trans (abs_of_nonneg h))
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  have lim := (top.sub (right.const_mul I)).add (left.const_mul I)
  simp only [mul_zero, sub_zero, add_zero, id] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have e := integral_boundary_rect_eq_zero_of_differentiableOn H (-R) (R + R * I)
    (by
      intro z hz
      apply (hd z _).differentiableWithinAt
      have hy := hz.2
      simp [uIcc_of_le hR] at hy
      exact hy.1)
  simp only [neg_im, ofReal_im, neg_zero, ofReal_zero, zero_mul, add_zero, neg_re,
    ofReal_re, add_re, mul_re, I_re, mul_zero, I_im, sub_zero, add_im, mul_im,
    mul_one, zero_add, smul_eq_mul, ofReal_neg] at e
  simp only [id, ofReal_neg]
  linear_combination -e

private lemma denom (x : ℝ) : 1 + (x : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (by positivity : 1 + x ^ 2 ≠ 0)

private lemma kernel (c : ℂ) :
    Integrable (fun x : ℝ => c / (1 + (x : ℂ) ^ 2)) ∧
    (∫ x : ℝ, c / (1 + (x : ℂ) ^ 2)) = (Real.pi : ℂ) * c := by
  have hi : Integrable (fun x : ℝ => (1 + (x : ℂ) ^ 2)⁻¹) := by
    simpa using (integrable_inv_one_add_sq.ofReal (𝕜 := ℂ))
  have he : (∫ x : ℝ, (1 + (x : ℂ) ^ 2)⁻¹) = (Real.pi : ℂ) := by
    have h := integral_complex_ofReal (μ := volume) (f := fun x : ℝ => (1 + x ^ 2)⁻¹)
    rw [integral_univ_inv_one_add_sq] at h
    simpa only [ofReal_inv, ofReal_add, ofReal_one, ofReal_pow] using h
  simp only [div_eq_mul_inv]
  exact ⟨hi.const_mul c, by rw [integral_const_mul, he, mul_comm]⟩

private lemma plusI (z : ℂ) (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- 从被积函数中扣除具有相同留数的有理函数，剩余部分可在上半平面闭合。 -/
private lemma evalPole {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 1) :
    Integrable (fun x : ℝ => g x / (1 + (x : ℂ) ^ 2)) ∧
    (∫ x : ℝ, g x / (1 + (x : ℂ) ^ 2)) =
      2 * (Real.pi : ℂ) * I * (g I / (2 * I)) := by
  have hi : Integrable (fun x : ℝ => g x / (1 + (x : ℂ) ^ 2)) := by
    simp only [div_eq_mul_inv]
    have hk : Integrable (fun x : ℝ => (1 + (x : ℂ) ^ 2)⁻¹) := by
      simpa using (kernel 1).1
    exact hk.bdd_mul (hg.continuous.comp continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x => hb x (by simp))
  let H : ℂ → ℂ := fun z => dslope g I z / (z + I)
  have hd (z : ℂ) (hz : 0 ≤ z.im) : DifferentiableAt ℂ H z :=
    (entireSlope hg I z).div (differentiableAt_id.add_const _) (plusI z hz)
  have hH (z : ℂ) (hz : 0 ≤ z.im) : (1 + z ^ 2) * H z = g z - g I := by
    unfold H
    rw [factor, mul_assoc, mul_div_cancel₀ _ (plusI z hz), slopeMul]
  have hbH (z : ℂ) (hz : 0 ≤ z.im) : ‖(1 + z ^ 2) * H z‖ ≤ 2 := by
    rw [hH z hz]
    exact (norm_sub_le _ _).trans ((add_le_add (hb z hz) (hb I (by simp))).trans (by norm_num))
  have hr : (fun x : ℝ => H x) =
      fun x : ℝ => g x / (1 + (x : ℂ) ^ 2) - g I / (1 + (x : ℂ) ^ 2) := by
    funext x
    rw [← sub_div, eq_div_iff (denom x), mul_comm]
    exact hH x (by simp)
  obtain ⟨hk, he⟩ := kernel (g I)
  have zero := closeUpper hd hbH (by rw [hr]; exact hi.sub hk)
  rw [hr, integral_sub hi hk, he, sub_eq_zero] at zero
  refine ⟨hi, ?_⟩
  rw [zero]
  field_simp [I_ne_zero]

private lemma symmetrize (t : ℝ) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, (1 + z ^ 2) * f z = cos (t * z) - cosh t) (x : ℝ) :
    f x = (exp (t * x * I) / (1 + (x : ℂ) ^ 2) +
      exp (t * (-(x : ℂ)) * I) / (1 + (-(x : ℂ)) ^ 2)) / 2 -
        cosh t / (1 + (x : ℂ) ^ 2) := by
  have e : f x = (cos (t * (x : ℂ)) - cosh t) / (1 + (x : ℂ) ^ 2) := by
    rw [eq_div_iff (denom x), mul_comm, hf]
  rw [e, Complex.cos, neg_sq, mul_neg]
  ring

end PoleIntegral

open PoleIntegral

theorem OMA.solution : type_of% @OMA.S_mo_141739_c2.main := by
  intro t ht
  obtain ⟨f, hd, hf⟩ := extend t
  let g : ℂ → ℂ := fun z => exp (t * z * I)
  let F : ℂ → ℂ := fun z => g z / (1 + z ^ 2)
  let G : ℂ → ℂ := fun z => g z / (z + I)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hb (z : ℂ) (hz : 0 ≤ z.im) : ‖g z‖ ≤ 1 := by
    unfold g
    rw [norm_exp, Real.exp_le_one_iff]
    simp [mul_re, mul_im, mul_nonneg ht.le hz]
  have hG : G I = exp (-(t : ℂ)) / (2 * I) := by
    simp [G, g, mul_assoc, two_mul]
  have hne : I + I ≠ 0 := plusI I (by simp)
  have hAn : AnalyticAt ℂ G I :=
    (hg.analyticAt I).div
      ((show Differentiable ℂ (fun z : ℂ => z + I) by fun_prop).analyticAt I) hne
  have hPole : ∀ᶠ z in 𝓝[≠] I, (z - I) * F z = G z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z - I ≠ 0 := sub_ne_zero.mpr hz
    unfold F G
    rw [factor, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn]
  obtain ⟨hi, he⟩ := evalPole hg hb
  have hres : (∫ x : ℝ, F x) = 2 * (Real.pi : ℂ) * I * G I := by
    unfold G
    rw [← two_mul]
    exact he
  have hs (x : ℝ) : f x = (F x + F (-(x : ℂ))) / 2 -
      cosh t / (1 + (x : ℂ) ^ 2) := symmetrize t hf x
  have hr : (fun x : ℝ => f x) = fun x : ℝ =>
      (F x + F ((-x : ℝ) : ℂ)) / 2 - cosh t / (1 + (x : ℂ) ^ 2) := by
    funext x
    rw [ofReal_neg, hs]
  obtain ⟨hk, ek⟩ := kernel (cosh t)
  change Integrable (fun x : ℝ => F x) at hi
  have ha : Integrable (fun x : ℝ => (F x + F ((-x : ℝ) : ℂ)) / 2) :=
    (hi.add hi.comp_neg).div_const (2 : ℂ)
  have hline : (∫ x : ℝ, f x) = (∫ x : ℝ, F x) - (Real.pi : ℂ) * cosh t := by
    rw [hr, integral_sub ha hk, ek, integral_div, integral_add hi hi.comp_neg,
      integral_neg_eq_self (fun x : ℝ => F x)]
    ring
  refine ⟨f, hd, hf, by rw [hr]; exact ha.sub hk, G, hAn,
    div_ne_zero (exp_ne_zero _) hne, hG, hPole, hs, hi, hres, hline, ?_⟩
  rw [hline, hres, hG, Complex.cosh, Complex.sinh]
  field_simp [I_ne_zero]
  ring
