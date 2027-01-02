import OMAStatements.S_mo_298284_c2

open OMA.S_mo_298284_c2 UnitAddTorus MeasureTheory
open Complex Real HurwitzZeta Filter Asymptotics Set

noncomputable section
namespace TorusCounterexample

lemma basis :
    ∃ B : HilbertBasis Mode ℂ (Lp ℂ 2 dxdy), ∀ n, ⇑(B n) =ᵐ[dxdy] ⇑(mFourier n) := by
  refine ⟨mFourierBasis, fun n => ?_⟩
  have h := coeFn_mFourierLp 2 n
  rw [← coe_mFourierBasis] at h
  exact h

lemma flat (c : ℝ) : totalCurvature c = 0 := by
  simp [totalCurvature, gaussianCurvature, density, traceHessian]

/- 一、计算度量的全谱。 -/

def Q (n : Mode) : ℝ := (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2

lemma Q_nonneg (n : Mode) : 0 ≤ Q n := by unfold Q; positivity

lemma Q_bound (n : Mode) : ‖n‖ ^ 2 ≤ Q n := by
  rw [EisensteinSeries.norm_eq_max_natAbs, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs,
    Int.cast_abs, Int.cast_abs]
  unfold Q
  rcases le_total |(n 0 : ℝ)| |(n 1 : ℝ)| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

lemma Q_pos {n : Mode} (hn : n ≠ 0) : 0 < Q n :=
  lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hn) _) (Q_bound n)

@[simp] lemma Q_zero : Q 0 = 0 := by simp [Q]

lemma Q_eq_zero (n : Mode) : Q n = 0 ↔ n = 0 :=
  ⟨fun h => by_contra fun hn => (Q_pos hn).ne' h, by rintro rfl; exact Q_zero⟩

def eigen (c : ℝ) (n : Mode) : ℝ := π * Q n / c

lemma second (a : ℂ) (k : ℤ) :
    deriv (deriv fun t : ℝ => a * fourier k (t : UnitAddCircle)) 0 =
      -(4 * (π : ℂ) ^ 2 * (k : ℂ) ^ 2) * a := by
  let w : ℂ := 2 * π * I * k
  let u : ℝ → ℂ := fun t => fourier k (t : UnitAddCircle)
  have hu (t : ℝ) : HasDerivAt u (w * u t) t := by
    simpa only [ofReal_one, div_one] using hasDerivAt_fourier 1 k t
  have h : deriv (fun t => a * u t) = fun t => a * (w * u t) :=
    funext fun t => ((hu t).const_mul a).deriv
  change deriv (deriv fun t => a * u t) 0 = _
  rw [h, (((hu 0).const_mul w).const_mul a).deriv]
  have h0 : u 0 = 1 := by simp [u]
  rw [h0, mul_one, ← sq, show w ^ 2 = -(4 * (π : ℂ) ^ 2 * (k : ℂ) ^ 2) by
    simp only [w, mul_pow, I_sq]; ring]
  exact mul_comm _ _

lemma mode_add (n : Mode) (p q : Torus) :
    mFourier n (p + q) = mFourier n p * mFourier n q := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma eigen_equation {c : ℝ} (hc : 0 < c) (n : Mode) (p : Torus) :
    laplaceBeltrami c (mFourier n) p = (eigen c n : ℂ) * mFourier n p := by
  have h₀ (t : ℝ) : mFourier n (p + ![(t : UnitAddCircle), 0]) =
      mFourier n p * fourier (n 0) (t : UnitAddCircle) := by
    rw [mode_add]
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, fourier_eval_zero, mul_one]
  have h₁ (t : ℝ) : mFourier n (p + ![0, (t : UnitAddCircle)]) =
      mFourier n p * fourier (n 1) (t : UnitAddCircle) := by
    rw [mode_add]
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, fourier_eval_zero, one_mul]
  simp only [laplaceBeltrami, traceHessian, h₀, h₁, second, density, eigen, Q]
  push_cast
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  field_simp
  ring

lemma lattice_sum {r : ℝ} (hr : 1 < r) :
    Summable fun n : Mode => 1 / (Q n) ^ r := by
  refine (EisensteinSeries.summable_one_div_norm_rpow
    (show 2 < 2 * r by linarith)).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · have := Q_nonneg n
    positivity
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow (show r ≠ 0 by linarith), Real.zero_rpow
      (show -(2 * r) ≠ 0 by linarith)]
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_mul (norm_nonneg _), Real.rpow_two, ← one_div]
  exact one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr hn) 2) r)
    (Real.rpow_le_rpow (sq_nonneg _) (Q_bound n) (by linarith))

/- 二、单位尺度的热迹。将一维 Jacobi 核平方，验证权为 1 的函数方程。 -/

def θ (t : ℝ) : ℂ := ↑(evenKernel 0 t)

lemma theta_decay (r : ℝ) : (fun t => θ t - 1) =O[atTop] (fun t : ℝ => t ^ r) := by
  simpa only [hurwitzEvenFEPair, Function.comp_apply, if_true, θ]
    using (hurwitzEvenFEPair 0).hf_top r

lemma heat_decay (r : ℝ) : (fun t => θ t ^ 2 - 1) =O[atTop] (fun t : ℝ => t ^ r) := by
  have h : (fun t => θ t + 1) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have h₀ := theta_decay 0
    simp only [Real.rpow_zero] at h₀
    have ha := h₀.add (isBigO_const_const (2 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0) atTop)
    simpa only [show ∀ z : ℂ, z - 1 + 2 = z + 1 from fun z => by ring] using ha
  simpa only [mul_one, show ∀ z : ℂ, (z - 1) * (z + 1) = z ^ 2 - 1 from fun z => by ring]
    using (theta_decay r).mul h

lemma heat_int : LocallyIntegrableOn (fun t => θ t ^ 2) (Ioi 0) :=
  ((continuous_ofReal.comp_continuousOn (continuousOn_evenKernel 0)).pow 2).locallyIntegrableOn
    measurableSet_Ioi

def heat : WeakFEPair ℂ where
  f := fun t => θ t ^ 2
  g := fun t => θ t ^ 2
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := heat_int
  hg_int := heat_int
  hk := one_pos
  hε := one_ne_zero
  h_feq x hx := by
    have H : θ (1 / x) = ↑(x ^ (1 / 2 : ℝ)) * θ x := by
      simpa only [θ, hurwitzEvenFEPair, Function.comp_apply, one_mul, smul_eq_mul,
        ← evenKernel_eq_cosKernel_of_zero] using (hurwitzEvenFEPair 0).h_feq x hx
    have hs : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le]
    rw [H, mul_pow, ← ofReal_pow, hs, Real.rpow_one, one_mul, smul_eq_mul]
  hf_top := heat_decay
  hg_top := heat_decay

lemma heat_trace {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Mode => if Q n = 0 then (0 : ℂ)
      else 1 * ↑(Real.exp (-π * Q n * t))) (heat.f t - heat.f₀) := by
  have h : HasSum (fun k : ℤ => Real.exp (-π * (k : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
    simpa using hasSum_int_evenKernel 0 ht
  have hp := h.mul h (summable_mul_of_summable_norm h.summable.norm h.summable.norm)
  have hm : HasSum (fun n : Mode => Real.exp (-π * Q n * t)) (evenKernel 0 t ^ 2) := by
    rw [sq]
    convert! (finTwoArrowEquiv ℤ).hasSum_iff.mpr hp using 2 with n
    change Real.exp _ = Real.exp (-π * (n 0 : ℝ) ^ 2 * t) * Real.exp (-π * (n 1 : ℝ) ^ 2 * t)
    rw [← Real.exp_add]
    unfold Q
    congr 1
    ring
  simpa only [Q_eq_zero, Q_zero, mul_zero, zero_mul, Real.exp_zero, ofReal_sub, ofReal_pow, ofReal_one,
    ofReal_zero, apply_ite ((↑) : ℝ → ℂ), one_mul, heat, θ] using
    (hasSum_ofReal.mpr (hasSum_ite_sub_hasSum hm 0))

/- 三、Mellin 变换及亚纯延拓。Λ₀ 是减去两个极点后的整函数。
用 Γ(s+1) = s Γ(s) 将 Λ 中的 −1/s 项单独处理，使零点取值显式可算。 -/

lemma mellin_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : Mode => (π : ℂ) ^ (-s) * Complex.Gamma s * 1 / (Q n : ℂ) ^ s)
      (heat.Λ s) := by
  rw [← (heat.hasMellin (s := s) hs).2]
  refine hasSum_mellin_pi_mul₀ (a := fun _ => 1) Q_nonneg
    (zero_lt_one.trans hs) (fun _ ht => heat_trace ht) ?_
  simpa only [norm_one] using lattice_sum hs

def base (s : ℂ) : ℂ :=
  (heat.Λ₀ s - 1 / (1 - s)) * (Complex.Gamma s)⁻¹ - (Complex.Gamma (s + 1))⁻¹

lemma base_eq {s : ℂ} (hs : s ≠ 0) : base s = heat.Λ s / Complex.Gamma s := by
  have h : heat.Λ s = heat.Λ₀ s - 1 / s - 1 / (1 - s) := by
    simp only [WeakFEPair.Λ, show heat.f₀ = 1 from rfl, show heat.g₀ = 1 from rfl,
      show heat.k = 1 from rfl, show heat.ε = 1 from rfl, ofReal_one, smul_eq_mul, mul_one]
  rw [base, h, Complex.Gamma_add_one s hs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma base_zero : base 0 = -1 := by
  simp [base, Complex.Gamma_zero, Complex.Gamma_one]

lemma shifted_diff : Differentiable ℂ (fun s => (Complex.Gamma (s + 1))⁻¹) :=
  Complex.differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const _))

lemma base_diff {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ base s := by
  have h : DifferentiableAt ℂ (fun z => 1 / (1 - z)) s :=
    (differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id)
      (sub_ne_zero.mpr (Ne.symm hs))
  exact (((heat.differentiable_Λ₀ s).sub h).mul (Complex.differentiable_one_div_Gamma s)).sub
    (shifted_diff s)

lemma entire_mero {f : ℂ → ℂ} (h : Differentiable ℂ f) : Meromorphic f :=
  meromorphicOn_univ.mp (analyticOnNhd_univ_iff_differentiable.mpr h).meromorphicOn

lemma base_mero : Meromorphic base := by
  have h : Meromorphic (fun s : ℂ => 1 / (1 - s)) :=
    (Meromorphic.const 1).div ((Meromorphic.const 1).sub (entire_mero differentiable_id))
  exact (((entire_mero heat.differentiable_Λ₀).sub h).mul
    (entire_mero Complex.differentiable_one_div_Gamma)).sub (entire_mero shifted_diff)

def spectral (c : ℝ) (s : ℂ) : ℂ := (c : ℂ) ^ s * base s

lemma spectral_series {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : Mode => if n = 0 then 0 else 1 / (eigen c n : ℂ) ^ s) (spectral c s) := by
  have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  have hg := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)
  rw [spectral, base_eq hs₀]
  convert! ((mellin_series hs).div_const (Complex.Gamma s)).mul_left ((c : ℂ) ^ s)
    using 2 with n
  by_cases hn : n = 0
  · simp [hn, Complex.zero_cpow hs₀]
  rw [if_neg hn, eigen, ofReal_div, div_cpow_ofReal_nonneg (mul_nonneg pi_pos.le (Q_nonneg n)) hc.le,
    ofReal_mul, mul_cpow_ofReal_nonneg pi_pos.le (Q_nonneg n), Complex.cpow_neg, mul_one,
    div_right_comm _ _ (Complex.Gamma s), mul_div_cancel_right₀ _ hg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma spectral_spec {c : ℝ} (hc : 0 < c) : IsSpectralZeta c (spectral c) := by
  obtain ⟨B, hB⟩ := basis
  have hd : Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ s) :=
    differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hc.ne'))
  refine ⟨⟨B, eigen c, hB, eigen_equation hc, ?_, ?_, fun _ hs => spectral_series hc hs⟩,
    (entire_mero hd).mul base_mero, fun s hs => (hd s).mul (base_diff hs)⟩
  · simp [eigen]
  · exact fun n hn => div_pos (mul_pos pi_pos (Q_pos hn)) hc

/- 四、两个曲面的总曲率均为零，但谱 ζ 函数在零点的导数相差 log 2。 -/

lemma spectral_deriv {c : ℝ} (hc : 0 < c) :
    deriv (spectral c) 0 = deriv base 0 - ↑(Real.log c) := by
  have h := (hasDerivAt_id' (0 : ℂ)).const_cpow (.inl (ofReal_ne_zero.mpr hc.ne'))
  have hd := (h.mul (base_diff zero_ne_one).hasDerivAt).deriv
  rw [Complex.ofReal_log hc.le]
  change deriv ((fun s : ℂ => (c : ℂ) ^ s) * base) 0 = _
  rw [hd, base_zero, Complex.cpow_zero]
  ring

end TorusCounterexample
end

open TorusCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_298284_c2.main := by
  by_cases h : deriv base 0 = 0
  · refine ⟨2, Or.inr rfl, two_pos, spectral 2, spectral_spec two_pos, ?_⟩
    rw [spectral_deriv two_pos, h, flat]
    simp only [zero_sub, ofReal_zero, mul_zero, ne_eq, neg_eq_zero, ofReal_eq_zero]
    exact (Real.log_pos one_lt_two).ne'
  · refine ⟨1, Or.inl rfl, one_pos, spectral 1, spectral_spec one_pos, ?_⟩
    rw [spectral_deriv one_pos, flat]
    simpa using h
