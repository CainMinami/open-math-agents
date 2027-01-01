import OMAStatements.S_mo_253544_c2

open MeasureTheory Set Filter Topology
open scoped BigOperators FourierTransform Real Interval

namespace OMA.P_mo_253544_c2

/-! ### 1. Basic Fourier helpers and even cosine integrals -/

lemma fourier_real_eq_exp (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * f t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring

lemma fourierInv_real_eq_exp (f : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ f t = ∫ w : ℝ, Complex.exp (2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * f w := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_real_eq_exp]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  push_cast; ring_nf

lemma integrable_exp_neg_abs {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ => Real.exp (-β * |x|)) volume := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-β * |x|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).congr_fun
      (fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-β * |x|)) (Iic 0) volume := by
    have h1 : Integrable (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-β * |y|)) x) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hpos
    have h2 : Integrable (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-β * |y|)) (-x)) volume :=
      h1.comp_neg
    have h3 : Integrable (fun x : ℝ => (Iio (0 : ℝ)).indicator (fun y => Real.exp (-β * |y|)) x) volume :=
      h2.congr (ae_of_all _ fun x => by
        by_cases hx : x ∈ Iio (0 : ℝ)
        · have hx' : -x ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith [mem_Iio.mp hx]
          dsimp only; rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, abs_neg]
        · have hx' : -x ∉ Ioi (0 : ℝ) := fun hh => hx (by simp only [mem_Iio]; linarith [mem_Ioi.mp hh])
          dsimp only; rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx])
    exact ((integrable_indicator_iff measurableSet_Iio).mp h3).congr_set_ae Iio_ae_eq_Iic.symm
  have : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := by ext x; simp
  rw [← integrableOn_univ, this]
  exact hneg.union hpos

lemma integral_even_eq_two_Ioi {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t)
    (hf : Integrable f volume) :
    ∫ t : ℝ, f t = 2 * ∫ t : ℝ in Ioi 0, f t := by
  have hunion : (Iic (0 : ℝ)) ∪ Ioi 0 = univ := by ext x; simp
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hleft : ∫ t : ℝ in Iic 0, f t = ∫ t : ℝ in Ioi 0, f t := by
    calc ∫ t : ℝ in Iic 0, f t
        = ∫ t : ℝ in Iic 0, f (-t) := setIntegral_congr_fun measurableSet_Iic fun t _ => (heven t).symm
      _ = ∫ t : ℝ in Ioi 0, f t := by simpa only [neg_zero] using integral_comp_neg_Iic (0 : ℝ) f
  rw [hleft]; ring

lemma even_half_line_cos {g : ℝ → ℂ} (heven : ∀ t : ℝ, g (-t) = g t)
    (hg : Integrable g volume) (A : ℝ) :
    ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g t =
      (1 / 2 : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * (A : ℂ) * t) * g t := by
  have hint_e : ∀ a : ℝ, Integrable (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * t) * g t) volume := by
    intro a
    have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * t)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine hg.norm.mono' (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [norm_mul, show Complex.I * (a : ℂ) * (t : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcos_eq : ∀ t : ℝ, (Real.cos (A * t) : ℂ) * g t =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (A : ℂ) * t) * g t +
        Complex.exp (Complex.I * ((-A : ℝ) : ℂ) * t) * g t) := by
    intro t
    have h1 : Complex.exp (Complex.I * (A : ℂ) * t) =
        (Real.cos (A * t) : ℂ) + (Real.sin (A * t) : ℂ) * Complex.I := by
      rw [show Complex.I * (A : ℂ) * (t : ℂ) = ((A * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have h2 : Complex.exp (Complex.I * ((-A : ℝ) : ℂ) * t) =
        (Real.cos (A * t) : ℂ) - (Real.sin (A * t) : ℂ) * Complex.I := by
      rw [show Complex.I * ((-A : ℝ) : ℂ) * (t : ℂ) = ((-(A * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    rw [h1, h2]; ring
  have hsym : ∫ t : ℝ, Complex.exp (Complex.I * ((-A : ℝ) : ℂ) * t) * g t =
      ∫ t : ℝ, Complex.exp (Complex.I * (A : ℂ) * t) * g t := by
    rw [← MeasureTheory.integral_neg_eq_self (f := fun t : ℝ => Complex.exp (Complex.I * (A : ℂ) * t) * g t)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [heven]; congr 2; push_cast; ring
  have hfull : ∫ t : ℝ, (Real.cos (A * t) : ℂ) * g t =
      ∫ t : ℝ, Complex.exp (Complex.I * (A : ℂ) * t) * g t := by
    calc ∫ t : ℝ, (Real.cos (A * t) : ℂ) * g t
        = ∫ t : ℝ, (1 / 2 : ℂ) * (Complex.exp (Complex.I * (A : ℂ) * t) * g t +
            Complex.exp (Complex.I * ((-A : ℝ) : ℂ) * t) * g t) :=
            integral_congr_ae (ae_of_all _ hcos_eq)
      _ = (1 / 2 : ℂ) * ((∫ t : ℝ, Complex.exp (Complex.I * (A : ℂ) * t) * g t) +
            (∫ t : ℝ, Complex.exp (Complex.I * ((-A : ℝ) : ℂ) * t) * g t)) := by
            rw [integral_const_mul, integral_add (hint_e A) (hint_e (-A))]
      _ = ∫ t : ℝ, Complex.exp (Complex.I * (A : ℂ) * t) * g t := by
            rw [hsym]; ring
  have hceven : ∀ t : ℝ, (Real.cos (A * (-t)) : ℂ) * g (-t) = (Real.cos (A * t) : ℂ) * g t := by
    intro t; rw [mul_neg, Real.cos_neg, heven]
  have hcint : Integrable (fun t : ℝ => (Real.cos (A * t) : ℂ) * g t) volume := by
    have hc : Continuous (fun t : ℝ => (Real.cos (A * t) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    refine hg.norm.mono' (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have htwo := integral_even_eq_two_Ioi hceven hcint
  rw [hfull] at htwo
  linear_combination (1 / 2 : ℂ) * htwo.symm

/-! ### 2. Parent Gaussian identity and half-line Gaussian / Lorentzian examples -/

lemma gaussian_full (a : ℝ) :
    (∫ t : ℝ, Complex.exp (Complex.I * (a : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(a : ℂ) ^ 2 / 4) := by
  have h := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num : (0 : ℝ) < (1 : ℂ).re) (a : ℂ)
  simpa only [neg_mul, one_mul, div_one, mul_one] using h

lemma gaussian_half_cos (A : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.cos (A * t) * Real.exp (-t ^ 2)) =
      Real.sqrt Real.pi / 2 * Real.exp (-A ^ 2 / 4) := by
  have hg : Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2)) volume := by
    have hre : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
      simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact hre.ofReal.congr (ae_of_all _ fun t => by simp [Complex.ofReal_exp])
  have hev : ∀ t : ℝ, Complex.exp (-((-t : ℝ) : ℂ) ^ 2) = Complex.exp (-(t : ℂ) ^ 2) := by
    intro t; push_cast; ring_nf
  have h := even_half_line_cos hev hg A
  rw [gaussian_full A] at h
  have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hre_eq := congrArg Complex.re h
  have hlhs : (∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * Complex.exp (-(t : ℂ) ^ 2)).re =
      ∫ t : ℝ in Ioi 0, Real.cos (A * t) * Real.exp (-t ^ 2) := by
    have hcast : (fun t : ℝ => (Real.cos (A * t) : ℂ) * Complex.exp (-(t : ℂ) ^ 2)) =
        (fun t : ℝ => ((Real.cos (A * t) * Real.exp (-t ^ 2) : ℝ) : ℂ)) := by
      ext t; simp [Complex.ofReal_exp]
    rw [hcast, integral_complex_ofReal, Complex.ofReal_re]
  rw [hlhs, hsqrt, show (1 / 2 : ℂ) * ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(A : ℂ) ^ 2 / 4)) =
      ((Real.sqrt Real.pi / 2 * Real.exp (-A ^ 2 / 4) : ℝ) : ℂ) by
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp]; push_cast; ring,
    Complex.ofReal_re] at hre_eq
  exact hre_eq

lemma integral_exp_complex_Ioi {α : ℂ} (hα : α.re < 0) :
    ∫ x : ℝ in Ioi 0, Complex.exp (α * (x : ℂ)) = -α⁻¹ := by
  have hne : α ≠ 0 := by intro hz; rw [hz, Complex.zero_re] at hα; exact lt_irrefl 0 hα
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)) / α) (Complex.exp (α * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ))) (Complex.exp (α * (x : ℂ)) * α) x :=
      h1.cexp
    simpa [mul_div_cancel_right₀ _ hne] using h2.div_const α
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (α * (x : ℂ))) (Ioi 0) volume := by
    have hdom := integrableOn_exp_mul_Ioi hα 0
    have hc : Continuous (fun x : ℝ => Complex.exp (α * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp, show (α * (x : ℂ)).re = α.re * x by simp]
  have htend : Tendsto (fun t : ℝ => Complex.exp (α * (t : ℂ)) / α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => ‖Complex.exp (α * (t : ℂ)) / α‖) atTop (𝓝 0) := by
      have he : Tendsto (fun t : ℝ => Real.exp (α.re * t) / ‖α‖) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα)).div_const ‖α‖
        simpa [zero_div] using this
      exact he.congr fun t => by
        rw [norm_div, Complex.norm_exp, show (α * (t : ℂ)).re = α.re * t by simp]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [div_eq_mul_inv] using h

lemma lorentzian_half_cos {c : ℝ} (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A) :
    (∫ t : ℝ in Ioi 0, Real.cos (A * t) / (t ^ 2 + c ^ 2)) =
      Real.pi / (2 * c) * Real.exp (-c * A) := by
  let h : ℝ → ℂ := fun x => (Real.exp (-2 * π * c * |x|) : ℂ)
  have hh_cont : Continuous h :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hh_int : Integrable h volume := by
    have h1 := integrable_exp_neg_abs (by positivity : 0 < 2 * π * c)
    exact h1.ofReal.congr (ae_of_all _ fun x => by simp [h, neg_mul])
  have hh_even : ∀ x : ℝ, h (-x) = h x := fun x => by simp [h, abs_neg]
  have hFh : ∀ w : ℝ, 𝓕 h w = (((c / π) / (w ^ 2 + c ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [fourier_real_eq_exp]
    have h1 := even_half_line_cos hh_even hh_int (-2 * π * w)
    have hcast : ∀ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * h t =
        Complex.exp (Complex.I * ((-2 * π * w : ℝ) : ℂ) * (t : ℂ)) * h t := by
      intro t; congr 2; push_cast; ring
    have hfull : ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * h t =
        2 * ∫ t : ℝ in Ioi 0, (Real.cos (-2 * π * w * t) : ℂ) * h t := by
      have : ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * h t =
          ∫ t : ℝ, Complex.exp (Complex.I * ((-2 * π * w : ℝ) : ℂ) * (t : ℂ)) * h t :=
        integral_congr_ae (ae_of_all _ hcast)
      rw [this]; linear_combination -2 * h1
    rw [hfull]
    have hα_re : ((-(2 * π * c : ℝ) : ℂ) - (2 * π * w : ℝ) * Complex.I).re < 0 := by
      simp; positivity
    have hI := integral_exp_complex_Ioi hα_re
    have hre_I : ∫ t : ℝ in Ioi 0, Real.cos (-2 * π * w * t) * Real.exp (-2 * π * c * t) =
        (c / (2 * π)) / (w ^ 2 + c ^ 2) := by
      have hre := congrArg Complex.re hI
      have hl : (∫ t : ℝ in Ioi 0,
            Complex.exp (((-(2 * π * c : ℝ) : ℂ) - (2 * π * w : ℝ) * Complex.I) * (t : ℂ))).re =
          ∫ t : ℝ in Ioi 0, Real.cos (-2 * π * w * t) * Real.exp (-2 * π * c * t) := by
        have hpt : ∀ t : ℝ,
            Complex.exp (((-(2 * π * c : ℝ) : ℂ) - (2 * π * w : ℝ) * Complex.I) * (t : ℂ)) =
            ((Real.cos (-2 * π * w * t) * Real.exp (-2 * π * c * t) : ℝ) : ℂ) +
              ((Real.sin (-2 * π * w * t) * Real.exp (-2 * π * c * t) : ℝ) : ℂ) * Complex.I := by
          intro t
          rw [show ((-(2 * π * c : ℝ) : ℂ) - (2 * π * w : ℝ) * Complex.I) * (t : ℂ) =
              ((-2 * π * c * t : ℝ) : ℂ) + ((-2 * π * w * t : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.exp_add, Complex.exp_mul_I]
          simp [Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin]; ring
        have hint_c : IntegrableOn (fun t : ℝ =>
            Real.cos (-2 * π * w * t) * Real.exp (-2 * π * c * t)) (Ioi 0) volume := by
          refine (integrableOn_exp_mul_Ioi (by linarith [show 0 < 2 * π * c by positivity] : -2 * π * c < 0) 0).mono'
            (by fun_prop) (ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
        have hint_s : IntegrableOn (fun t : ℝ =>
            Real.sin (-2 * π * w * t) * Real.exp (-2 * π * c * t)) (Ioi 0) volume := by
          refine (integrableOn_exp_mul_Ioi (by linarith [show 0 < 2 * π * c by positivity] : -2 * π * c < 0) 0).mono'
            (by fun_prop) (ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _))
        rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hpt t,
          integral_add hint_c.ofReal (hint_s.ofReal.mul_const _),
          integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
        simp
      have hr : (-((-(2 * π * c : ℝ) : ℂ) - (2 * π * w : ℝ) * Complex.I)⁻¹).re =
          (c / (2 * π)) / (w ^ 2 + c ^ 2) := by
        rw [show -((-(2 * π * c : ℝ) : ℂ) - (2 * π * w : ℝ) * Complex.I)⁻¹ =
            ((2 * π * c : ℝ) + (2 * π * w : ℝ) * Complex.I)⁻¹ by
            rw [← inv_neg]; congr 1; ring]
        rw [Complex.inv_re, Complex.normSq_apply]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have hd : w ^ 2 + c ^ 2 ≠ 0 := by positivity
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        field_simp [hpi, hd]; ring
      rw [hl, hr] at hre; exact hre
    have hlhs_eq : ∫ t : ℝ in Ioi 0, (Real.cos (-2 * π * w * t) : ℂ) * h t =
        ((∫ t : ℝ in Ioi 0, Real.cos (-2 * π * w * t) * Real.exp (-2 * π * c * t) : ℝ) : ℂ) := by
      have hcongr : ∫ t : ℝ in Ioi 0, (Real.cos (-2 * π * w * t) : ℂ) * h t =
          ∫ t : ℝ in Ioi 0, ((Real.cos (-2 * π * w * t) * Real.exp (-2 * π * c * t) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          simp [h, abs_of_pos (mem_Ioi.mp ht), Complex.ofReal_exp]
      rw [hcongr, integral_complex_ofReal]
    rw [hlhs_eq, hre_I]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hd : (w : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : w ^ 2 + c ^ 2 ≠ 0)
    field_simp [hpi, hd]
  have hFh_int : Integrable (𝓕 h) volume := by
    have hl_int : Integrable (fun w : ℝ => (1 + w ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    let K : ℝ := (c / π) * max 1 (1 / c ^ 2)
    refine (hl_int.const_mul K).mono'
      ((Complex.continuous_ofReal.comp
        (continuous_const.div (continuous_pow 2 |>.add continuous_const)
          fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_of_pos hc)))).aestronglyMeasurable.congr (ae_of_all _ fun w => (hFh w).symm))
      (ae_of_all _ fun w => by
        rw [hFh w, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (c / π) / (w ^ 2 + c ^ 2))]
        have hcmp : 1 + w ^ 2 ≤ max 1 (1 / c ^ 2) * (w ^ 2 + c ^ 2) := by
          have h1 : 1 ≤ max 1 (1 / c ^ 2) := le_max_left _ _
          have h2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
          have h3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
            calc (1 : ℝ) = (1 / c ^ 2) * c ^ 2 := by field_simp [hc.ne']
              _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr
          nlinarith [sq_nonneg w]
        have hd1 : 0 < w ^ 2 + c ^ 2 := by positivity
        have hd2 : 0 < 1 + w ^ 2 := by positivity
        calc (c / π) / (w ^ 2 + c ^ 2)
            = (c / π) * ((w ^ 2 + c ^ 2)⁻¹) := by ring
          _ ≤ (c / π) * (max 1 (1 / c ^ 2) * (1 + w ^ 2)⁻¹) := by
              gcongr
              rw [inv_le_iff_one_le_mul₀ hd1]
              calc (1 : ℝ) = (1 + w ^ 2) * (1 + w ^ 2)⁻¹ := by field_simp [hd2.ne']
                _ ≤ (max 1 (1 / c ^ 2) * (w ^ 2 + c ^ 2)) * (1 + w ^ 2)⁻¹ := by gcongr
                _ = max 1 (1 / c ^ 2) * (1 + w ^ 2)⁻¹ * (w ^ 2 + c ^ 2) := by ring
          _ = K * (1 + w ^ 2)⁻¹ := by simp only [K]; ring)
  have hinv := congrFun (hh_cont.fourierInv_fourier_eq hh_int hFh_int) (A / (2 * π))
  rw [fourierInv_real_eq_exp] at hinv
  have hinv_eq : ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (((A / (2 * π)) * w : ℝ) : ℂ)) *
        (((c / π) / (w ^ 2 + c ^ 2) : ℝ) : ℂ) = (Real.exp (-c * A) : ℂ) := by
    have hL : ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (((A / (2 * π)) * w : ℝ) : ℂ)) *
          (((c / π) / (w ^ 2 + c ^ 2) : ℝ) : ℂ) =
        ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (((A / (2 * π)) * w : ℝ) : ℂ)) * 𝓕 h w :=
      integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [hFh w])
    rw [hL, hinv]
    simp only [h, abs_of_nonneg (by positivity : 0 ≤ A / (2 * π))]
    congr 1; field_simp [Real.pi_ne_zero]
  have hpull : ∫ w : ℝ, Complex.exp (Complex.I * (A : ℂ) * (w : ℂ)) *
        ((1 / (w ^ 2 + c ^ 2) : ℝ) : ℂ) = ((Real.pi / c * Real.exp (-c * A) : ℝ) : ℂ) := by
    have hcongr : ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (((A / (2 * π)) * w : ℝ) : ℂ)) *
          (((c / π) / (w ^ 2 + c ^ 2) : ℝ) : ℂ) =
        ((c / π : ℝ) : ℂ) * ∫ w : ℝ, Complex.exp (Complex.I * (A : ℂ) * (w : ℂ)) *
          ((1 / (w ^ 2 + c ^ 2) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      have he : 2 * π * Complex.I * (((A / (2 * π)) * w : ℝ) : ℂ) = Complex.I * (A : ℂ) * (w : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      dsimp only; rw [he]; push_cast; ring
    rw [hcongr] at hinv_eq
    have hne : ((c / π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ hne
    rw [hinv_eq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hlor_int : Integrable (fun w : ℝ => ((1 / (w ^ 2 + c ^ 2) : ℝ) : ℂ)) volume := by
    have hre : Integrable (fun w : ℝ => (1 / (w ^ 2 + c ^ 2) : ℝ)) volume := by
      refine (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2))).mono'
        (continuous_const.div (continuous_pow 2 |>.add continuous_const)
          fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_of_pos hc))).aestronglyMeasurable
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (w ^ 2 + c ^ 2))]
          have h1 : 1 ≤ max 1 (1 / c ^ 2) := le_max_left _ _
          have h2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
          have h3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
            calc (1 : ℝ) = (1 / c ^ 2) * c ^ 2 := by field_simp [hc.ne']
              _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr
          have hcmp : 1 + w ^ 2 ≤ max 1 (1 / c ^ 2) * (w ^ 2 + c ^ 2) := by nlinarith [sq_nonneg w]
          have hd1 : 0 < w ^ 2 + c ^ 2 := by positivity
          have hd2 : 0 < 1 + w ^ 2 := by positivity
          rw [one_div, inv_le_iff_one_le_mul₀ hd1]
          calc (1 : ℝ) = (1 + w ^ 2) * (1 + w ^ 2)⁻¹ := by field_simp [hd2.ne']
            _ ≤ (max 1 (1 / c ^ 2) * (w ^ 2 + c ^ 2)) * (1 + w ^ 2)⁻¹ := by gcongr
            _ = max 1 (1 / c ^ 2) * (1 + w ^ 2)⁻¹ * (w ^ 2 + c ^ 2) := by ring)
    exact hre.ofReal
  have hev_lor : ∀ t : ℝ, ((1 / ((-t) ^ 2 + c ^ 2) : ℝ) : ℂ) = ((1 / (t ^ 2 + c ^ 2) : ℝ) : ℂ) :=
    fun t => by ring_nf
  have hcos := even_half_line_cos hev_lor hlor_int A
  rw [hpull] at hcos
  have hre := congrArg Complex.re hcos
  have hl : (∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * ((1 / (t ^ 2 + c ^ 2) : ℝ) : ℂ)).re =
      ∫ t : ℝ in Ioi 0, Real.cos (A * t) / (t ^ 2 + c ^ 2) := by
    have : ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * ((1 / (t ^ 2 + c ^ 2) : ℝ) : ℂ) =
        ∫ t : ℝ in Ioi 0, ((Real.cos (A * t) / (t ^ 2 + c ^ 2) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by push_cast; ring
    rw [this, integral_complex_ofReal, Complex.ofReal_re]
  rw [hl, show (1 / 2 : ℂ) * ((Real.pi / c * Real.exp (-c * A) : ℝ) : ℂ) =
      ((Real.pi / (2 * c) * Real.exp (-c * A) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at hre
  exact hre

/-! ### 3. Super-polynomial decay `o(A^(-n))` via repeated integration by parts -/

lemma iteratedDeriv_neg_even {g : ℝ → ℂ} (heven : ∀ t : ℝ, g (-t) = g t)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ n : ℕ, ∀ t : ℝ, iteratedDeriv n g (-t) = (-1 : ℂ) ^ n * iteratedDeriv n g t := by
  intro n
  induction n with
  | zero => intro t; simpa [iteratedDeriv_zero] using heven t
  | succ n ih =>
    intro t
    have hdiff : Differentiable ℝ (iteratedDeriv n g) :=
      hsmooth.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
    have hd_lhs : HasDerivAt (fun x : ℝ => iteratedDeriv n g (-x))
        (iteratedDeriv (n + 1) g (-t) * (-1)) t := by
      have hcomp := (hdiff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
      rw [show iteratedDeriv (n + 1) g (-t) * (-1) = (-1 : ℝ) • deriv (iteratedDeriv n g) (-t) by
        rw [iteratedDeriv_succ, Complex.real_smul]; push_cast; ring]
      exact hcomp
    have hd_rhs : HasDerivAt (fun x : ℝ => (-1 : ℂ) ^ n * iteratedDeriv n g x)
        ((-1 : ℂ) ^ n * iteratedDeriv (n + 1) g t) t := by
      simpa only [← iteratedDeriv_succ] using (hdiff t).hasDerivAt.const_mul ((-1 : ℂ) ^ n)
    have heq_f : (fun x : ℝ => iteratedDeriv n g (-x)) =
        (fun x : ℝ => (-1 : ℂ) ^ n * iteratedDeriv n g x) := funext ih
    rw [heq_f] at hd_lhs
    have h := hd_lhs.unique hd_rhs
    rw [pow_succ]; linear_combination -h

lemma riemann_lebesgue_cos_sin {h : ℝ → ℂ} (hh : IntegrableOn h (Ioi 0) volume) :
    Tendsto (fun A : ℝ => ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * h t) atTop (𝓝 0) ∧
    Tendsto (fun A : ℝ => ∫ t : ℝ in Ioi 0, (Real.sin (A * t) : ℂ) * h t) atTop (𝓝 0) := by
  let H : ℝ → ℂ := (Ioi (0 : ℝ)).indicator h
  have hH : Integrable H volume := (integrable_indicator_iff measurableSet_Ioi).mpr hh
  have hrl : Tendsto (𝓕 H) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier H
  have hpos : Tendsto (fun A : ℝ => 𝓕 H (A / (2 * π))) atTop (𝓝 0) :=
    hrl.comp (Filter.Tendsto.mono_right
      (tendsto_id.atTop_div_const (by positivity : 0 < 2 * π))
      (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right))
  have hneg : Tendsto (fun A : ℝ => 𝓕 H (-(A / (2 * π)))) atTop (𝓝 0) :=
    hrl.comp (Filter.Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity : 0 < 2 * π)))
      (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left))
  have hint_e : ∀ w : ℝ, Integrable (fun t : ℝ =>
      Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * H t) volume := fun w =>
    hH.norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable.mul
        hH.aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [norm_mul, show -2 * π * Complex.I * ((t * w : ℝ) : ℂ) =
          ((-(2 * π * (t * w)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  constructor
  · have ht := (hpos.add hneg).const_mul (1 / 2 : ℂ)
    rw [add_zero, mul_zero] at ht
    refine ht.congr fun A => ?_
    rw [fourier_real_eq_exp, fourier_real_eq_exp, ← integral_add (hint_e _) (hint_e _),
      ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · simp only [H, Set.indicator_of_mem ht0]
      have e1 : -2 * π * Complex.I * ((t * (A / (2 * π)) : ℝ) : ℂ) =
          ((-(A * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      have e2 : -2 * π * Complex.I * ((t * -(A / (2 * π)) : ℝ) : ℂ) =
          ((A * t : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.ofReal_cos]; ring
    · simp [H, ht0]
  · have ht := (hneg.sub hpos).const_mul (1 / (2 * Complex.I) : ℂ)
    rw [sub_zero, mul_zero] at ht
    refine ht.congr fun A => ?_
    rw [fourier_real_eq_exp, fourier_real_eq_exp, ← integral_sub (hint_e _) (hint_e _),
      ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · simp only [H, Set.indicator_of_mem ht0]
      have e1 : -2 * π * Complex.I * ((t * (A / (2 * π)) : ℝ) : ℂ) =
          ((-(A * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      have e2 : -2 * π * Complex.I * ((t * -(A / (2 * π)) : ℝ) : ℂ) =
          ((A * t : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.ofReal_sin]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      ring_nf
      rw [Complex.I_sq]; ring
    · simp [H, ht0]

lemma rapid_decay_even (g : ℝ → ℂ) (heven : ∀ t : ℝ, g (-t) = g t)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hlim : ∀ n : ℕ, Tendsto (iteratedDeriv n g) atTop (𝓝 0))
    (hint : ∀ n : ℕ, IntegrableOn (iteratedDeriv n g) (Ioi 0) volume) :
    ∀ n : ℕ,
      Tendsto (fun A : ℝ => (A : ℂ) ^ n * ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g t)
        atTop (𝓝 0) := by
  have hint_cos : ∀ (m : ℕ) (A : ℝ),
      IntegrableOn (fun t : ℝ => (Real.cos (A * t) : ℂ) * iteratedDeriv m g t) (Ioi 0) volume := by
    intro m A
    refine (hint m).norm.mono'
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable.mul (hint m).aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
  have hint_sin : ∀ (m : ℕ) (A : ℝ),
      IntegrableOn (fun t : ℝ => (Real.sin (A * t) : ℂ) * iteratedDeriv m g t) (Ioi 0) volume := by
    intro m A
    refine (hint m).norm.mono'
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable.mul (hint m).aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
  have hibp_cos : ∀ (m : ℕ) (A : ℝ),
      (A : ℂ) * ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv m g t =
        -∫ t : ℝ in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv (m + 1) g t := by
    intro m A
    have hdiff : Differentiable ℝ (iteratedDeriv m g) :=
      hsmooth.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (Real.sin (A * t) : ℂ))
        ((A : ℂ) * (Real.cos (A * x) : ℂ)) x := by
      intro x _
      have hr : HasDerivAt (fun t : ℝ => Real.sin (A * t)) (A * Real.cos (A * x)) x := by
        simpa only [mul_one, mul_comm, id_eq] using ((hasDerivAt_id x).const_mul A).sin
      simpa [Complex.ofReal_mul] using hr.ofReal_comp
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
      intro x _; simpa only [← iteratedDeriv_succ] using (hdiff x).hasDerivAt
    have hzero : Tendsto (fun t : ℝ => (Real.sin (A * t) : ℂ) * iteratedDeriv m g t)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => (Real.sin (A * t) : ℂ) * iteratedDeriv m g t) :=
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).mul hdiff.continuous
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (fun t : ℝ => (Real.sin (A * t) : ℂ) * iteratedDeriv m g t)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun t => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (hlim m)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have hsum_int : IntegrableOn (fun x : ℝ =>
        ((A : ℂ) * (Real.cos (A * x) : ℂ)) * iteratedDeriv m g x +
          (Real.sin (A * x) : ℂ) * iteratedDeriv (m + 1) g x) (Ioi 0) volume :=
      (IntegrableOn.congr_fun ((hint_cos m A).const_mul (A : ℂ)) (fun _ _ => by ring) measurableSet_Ioi).add
        (hint_sin (m + 1) A)
    have h := integral_Ioi_deriv_mul_eq_sub hu hv hsum_int hzero hinf
    rw [sub_self, integral_add
      (IntegrableOn.congr_fun ((hint_cos m A).const_mul (A : ℂ)) (fun _ _ => by ring) measurableSet_Ioi)
      (hint_sin (m + 1) A)] at h
    have hpull : ∫ x : ℝ in Ioi 0, (A : ℂ) * (Real.cos (A * x) : ℂ) * iteratedDeriv m g x =
        (A : ℂ) * ∫ x : ℝ in Ioi 0, (Real.cos (A * x) : ℂ) * iteratedDeriv m g x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    rw [hpull] at h
    linear_combination h
  have hibp_sin_odd : ∀ (k : ℕ) (A : ℝ),
      (A : ℂ) * ∫ t : ℝ in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv (2 * k + 1) g t =
        ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv (2 * k + 2) g t := by
    intro k A
    let m := 2 * k + 1
    have hdiff : Differentiable ℝ (iteratedDeriv m g) :=
      hsmooth.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have hval0 : iteratedDeriv m g 0 = 0 := by
      have hh := iteratedDeriv_neg_even heven hsmooth m 0
      simp only [neg_zero, m, pow_add, pow_mul, pow_one, show (-1 : ℂ) ^ 2 = 1 by norm_num,
        one_pow, one_mul, neg_one_mul] at hh
      linear_combination (1 / 2 : ℂ) * hh
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(Real.cos (A * t) : ℂ))
        ((A : ℂ) * (Real.sin (A * x) : ℂ)) x := by
      intro x _
      have hr : HasDerivAt (fun t : ℝ => -Real.cos (A * t)) (A * Real.sin (A * x)) x := by
        simpa only [mul_one, mul_comm, id_eq, neg_mul, mul_neg, neg_neg, Pi.neg_def] using ((hasDerivAt_id x).const_mul A).cos.neg
      simpa [Complex.ofReal_neg, Complex.ofReal_mul] using hr.ofReal_comp
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
      intro x _; simpa only [← iteratedDeriv_succ] using (hdiff x).hasDerivAt
    have hzero : Tendsto (fun t : ℝ => -(Real.cos (A * t) : ℂ) * iteratedDeriv m g t)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => -(Real.cos (A * t) : ℂ) * iteratedDeriv m g t) :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).neg.mul hdiff.continuous
      simpa [hval0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (fun t : ℝ => -(Real.cos (A * t) : ℂ) * iteratedDeriv m g t)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun t => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (hlim m)))
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hsum_int : IntegrableOn (fun x : ℝ =>
        ((A : ℂ) * (Real.sin (A * x) : ℂ)) * iteratedDeriv m g x +
          -(Real.cos (A * x) : ℂ) * iteratedDeriv (m + 1) g x) (Ioi 0) volume :=
      (IntegrableOn.congr_fun ((hint_sin m A).const_mul (A : ℂ)) (fun _ _ => by simp only [mul_assoc]) measurableSet_Ioi).add
        (IntegrableOn.congr_fun (hint_cos (m + 1) A).neg (fun _ _ => by simp only [Pi.neg_apply, neg_mul]) measurableSet_Ioi)
    have h := integral_Ioi_deriv_mul_eq_sub hu hv hsum_int hzero hinf
    rw [sub_self, integral_add
      (IntegrableOn.congr_fun ((hint_sin m A).const_mul (A : ℂ)) (fun _ _ => by simp only [mul_assoc]) measurableSet_Ioi)
      (IntegrableOn.congr_fun (hint_cos (m + 1) A).neg (fun _ _ => by simp only [Pi.neg_apply, neg_mul]) measurableSet_Ioi)] at h
    have hpull1 : ∫ x : ℝ in Ioi 0, (A : ℂ) * (Real.sin (A * x) : ℂ) * iteratedDeriv m g x =
        (A : ℂ) * ∫ x : ℝ in Ioi 0, (Real.sin (A * x) : ℂ) * iteratedDeriv m g x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    have hpull2 : ∫ x : ℝ in Ioi 0, -(Real.cos (A * x) : ℂ) * iteratedDeriv (m + 1) g x =
        -∫ x : ℝ in Ioi 0, (Real.cos (A * x) : ℂ) * iteratedDeriv (m + 1) g x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    rw [hpull1, hpull2] at h
    linear_combination h
  have hpow_eq : ∀ n : ℕ, ∀ A : ℝ,
      (A : ℂ) ^ n * ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g t =
        if n % 2 = 0 then
          (-1 : ℂ) ^ (n / 2) * ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv n g t
        else
          (-1 : ℂ) ^ (n / 2 + 1) * ∫ t : ℝ in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv n g t := by
    intro n
    induction n with
    | zero => intro A; simp [iteratedDeriv_zero]
    | succ n ih =>
      intro A
      rw [pow_succ', mul_assoc, ih A]
      by_cases hn : n % 2 = 0
      · have hne : (n + 1) % 2 ≠ 0 := by omega
        have hd : (n + 1) / 2 = n / 2 := by omega
        rw [if_pos hn, if_neg hne, hd]
        calc (A : ℂ) * ((-1 : ℂ) ^ (n / 2) * ∫ t in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv n g t)
            = (-1 : ℂ) ^ (n / 2) * ((A : ℂ) * ∫ t in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv n g t) := by ring
          _ = (-1 : ℂ) ^ (n / 2) * (-∫ t in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv (n + 1) g t) := by
                rw [hibp_cos n A]
          _ = (-1 : ℂ) ^ (n / 2 + 1) * ∫ t in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv (n + 1) g t := by
                rw [pow_succ]; ring
      · have he : (n + 1) % 2 = 0 := by omega
        have hodd : n = 2 * (n / 2) + 1 := by omega
        have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [if_neg hn, if_pos he, hd]
        calc (A : ℂ) * ((-1 : ℂ) ^ (n / 2 + 1) * ∫ t in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv n g t)
            = (-1 : ℂ) ^ (n / 2 + 1) *
                ((A : ℂ) * ∫ t in Ioi 0, (Real.sin (A * t) : ℂ) * iteratedDeriv (2 * (n / 2) + 1) g t) := by
                rw [← hodd]; ring
          _ = (-1 : ℂ) ^ (n / 2 + 1) *
                ∫ t in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv (2 * (n / 2) + 2) g t := by
                rw [hibp_sin_odd (n / 2) A]
          _ = (-1 : ℂ) ^ (n / 2 + 1) *
                ∫ t in Ioi 0, (Real.cos (A * t) : ℂ) * iteratedDeriv (n + 1) g t := by
                rw [show 2 * (n / 2) + 2 = n + 1 by omega]
  intro n
  have hrl := riemann_lebesgue_cos_sin (hint n)
  by_cases hn : n % 2 = 0
  · have ht := hrl.1.const_mul ((-1 : ℂ) ^ (n / 2))
    rw [mul_zero] at ht
    exact ht.congr fun A => by rw [hpow_eq n A, if_pos hn]
  · have ht := hrl.2.const_mul ((-1 : ℂ) ^ (n / 2 + 1))
    rw [mul_zero] at ht
    exact ht.congr fun A => by rw [hpow_eq n A, if_neg hn]

/-! ### 4. Paley-Wiener forward bound (contour shift on horizontal strip) -/

lemma paley_wiener_forward (c : ℝ) (_hc : 0 < c) (g : ℂ → ℂ)
    (heven : ∀ z : ℂ, g (-z) = g z)
    (hdiff : DifferentiableOn ℂ g {z : ℂ | |z.im| < c})
    (r : ℝ) (hr0 : 0 < r) (hrc : r < c) (M : ℝ) (_hM : 0 ≤ M)
    (hint : ∀ y : ℝ, |y| ≤ r → Integrable (fun t : ℝ => g ((t : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hbd : ∀ y : ℝ, |y| ≤ r → ∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M)
    (hvan : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ |t| → ∀ y : ℝ, |y| ≤ r → ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε)
    (A : ℝ) (hA : 0 ≤ A) :
    ‖∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g (t : ℂ)‖ ≤ (M / 2) * Real.exp (-r * A) := by
  let f : ℂ → ℂ := fun z => Complex.exp (Complex.I * (A : ℂ) * z) * g z
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < c} :=
    ((Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn).mul hdiff
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ t : ℝ in (-T)..T, f (t : ℂ)) - (∫ t : ℝ in (-T)..T, f ((t : ℂ) + (r : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..r, f ((T : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..r, f ((-(T : ℂ)) + (y : ℂ) * Complex.I)) = 0 := by
    intro T hT
    have hsub : ([[(-(T : ℂ)).re, ((T : ℂ) + (r : ℂ) * Complex.I).re]] ×ℂ
        [[(-(T : ℂ)).im, ((T : ℂ) + (r : ℂ) * Complex.I).im]]) ⊆ {z : ℂ | |z.im| < c} := by
      intro z hz
      simp only [Complex.mem_reProdIm, Complex.neg_re, Complex.ofReal_re, Complex.add_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.neg_im, neg_zero, Complex.add_im, Complex.mul_im,
        zero_add, mem_uIcc] at hz
      simp only [mem_ofPred_eq]
      rcases hz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (try rw [abs_of_nonneg h1]) <;> linarith
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (-(T : ℂ)) ((T : ℂ) + (r : ℂ) * Complex.I) (hf_diff.mono hsub)
    simpa only [Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.neg_im, neg_zero, Complex.add_im, Complex.mul_im, zero_add,
      Complex.ofReal_zero, zero_mul, smul_eq_mul, Complex.ofReal_neg] using h
  have hf_int_y : ∀ y : ℝ, |y| ≤ r →
      Integrable (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro y hy
    have hgy := hint y hy
    have hc_e : Continuous (fun t : ℝ =>
        Complex.exp (Complex.I * (A : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))
    refine (hgy.norm.const_mul (Real.exp (-y * A))).mono'
      (hc_e.aestronglyMeasurable.mul hgy.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * (A : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)).re = -y * A by
        simp [mul_add]; ring]
  have hshift_eq : ∫ t : ℝ, f (t : ℂ) = ∫ t : ℝ, f ((t : ℂ) + (r : ℂ) * Complex.I) := by
    have ht1 : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f (t : ℂ)) atTop
        (𝓝 (∫ t : ℝ, f (t : ℂ))) := by
      have hf0 : Integrable (fun t : ℝ => f (t : ℂ)) volume := by
        simpa using hf_int_y 0 (by simp [hr0.le])
      exact MeasureTheory.intervalIntegral_tendsto_integral hf0
        tendsto_neg_atTop_atBot tendsto_id
    have ht2 : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f ((t : ℂ) + (r : ℂ) * Complex.I)) atTop
        (𝓝 (∫ t : ℝ, f ((t : ℂ) + (r : ℂ) * Complex.I))) :=
      MeasureTheory.intervalIntegral_tendsto_integral (hf_int_y r (by simp [abs_of_pos hr0]))
        tendsto_neg_atTop_atBot tendsto_id
    have hside_zero : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun T : ℝ => ∫ y : ℝ in (0 : ℝ)..r, f (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T₀, hT₀, hTvan⟩ := hvan (ε / (r + 1)) (by positivity)
      refine ⟨T₀, fun T hT => ?_⟩
      rw [dist_zero_right]
      have habs : T₀ ≤ |sgn * T| := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos (lt_of_lt_of_le hT₀ hT)]; exact hT
      have hbd_y : ∀ y ∈ uIoc (0 : ℝ) r,
          ‖f (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε / (r + 1) := by
        intro y hy
        rw [uIoc_of_le hr0.le] at hy
        rw [norm_mul, Complex.norm_exp,
          show (Complex.I * (A : ℂ) * (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -y * A by
            simp [mul_add]; ring]
        have he1 : Real.exp (-y * A) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
        calc Real.exp (-y * A) * ‖g (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ 1 * (ε / (r + 1)) := mul_le_mul he1
                (hTvan (sgn * T) habs y (by rw [abs_of_pos hy.1]; exact hy.2))
                (norm_nonneg _) (by norm_num)
          _ = ε / (r + 1) := one_mul _
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
      rw [abs_of_pos (by linarith : 0 < r - 0), sub_zero] at hint_bd
      calc ‖∫ y : ℝ in (0 : ℝ)..r, f (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ε / (r + 1) * r := hint_bd
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    have hdiff_tend : Tendsto (fun T : ℝ =>
        (∫ t : ℝ in (-T)..T, f (t : ℂ)) -
        (∫ t : ℝ in (-T)..T, f ((t : ℂ) + (r : ℂ) * Complex.I))) atTop
        (𝓝 ((∫ t : ℝ, f (t : ℂ)) - ∫ t : ℝ, f ((t : ℂ) + (r : ℂ) * Complex.I))) :=
      ht1.sub ht2
    have hzero_tend : Tendsto (fun T : ℝ =>
        Complex.I * (∫ y : ℝ in (0 : ℝ)..r, f ((-(T : ℂ)) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..r, f ((T : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
      have h1 := (hside_zero (-1) (by norm_num)).const_mul Complex.I
      have h2 := (hside_zero 1 (by norm_num)).const_mul Complex.I
      have hs := h1.sub h2
      simp only [mul_zero, sub_self] at hs
      refine hs.congr fun T => by simp
    have heq_ev : (fun T : ℝ =>
        (∫ t : ℝ in (-T)..T, f (t : ℂ)) -
        (∫ t : ℝ in (-T)..T, f ((t : ℂ) + (r : ℂ) * Complex.I))) =ᶠ[atTop]
        (fun T : ℝ =>
        Complex.I * (∫ y : ℝ in (0 : ℝ)..r, f ((-(T : ℂ)) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..r, f ((T : ℂ) + (y : ℂ) * Complex.I))) := by
      filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T hT
      linear_combination hrect T hT
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_tend (hzero_tend.congr' heq_ev.symm))
  have hg0_int : Integrable (fun t : ℝ => g (t : ℂ)) volume := by
    simpa using hint 0 (by simp [hr0.le])
  have hcos := even_half_line_cos (fun t => by simpa using heven (t : ℂ)) hg0_int A
  rw [hcos, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hfull_bd : ‖∫ t : ℝ, f (t : ℂ)‖ ≤ M * Real.exp (-r * A) := by
    rw [hshift_eq]
    calc ‖∫ t : ℝ, f ((t : ℂ) + (r : ℂ) * Complex.I)‖
        ≤ ∫ t : ℝ, ‖f ((t : ℂ) + (r : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, Real.exp (-r * A) * ‖g ((t : ℂ) + (r : ℂ) * Complex.I)‖ :=
            integral_congr_ae (ae_of_all _ fun t => by
              dsimp only [f]
              rw [norm_mul, Complex.norm_exp,
                show (Complex.I * (A : ℂ) * ((t : ℂ) + (r : ℂ) * Complex.I)).re = -r * A by
                  simp [mul_add]; ring])
      _ = Real.exp (-r * A) * ∫ t : ℝ, ‖g ((t : ℂ) + (r : ℂ) * Complex.I)‖ := integral_const_mul _ _
      _ ≤ Real.exp (-r * A) * M :=
            mul_le_mul_of_nonneg_left (hbd r (by simp [abs_of_pos hr0])) (Real.exp_pos _).le
      _ = M * Real.exp (-r * A) := mul_comm _ _
  calc (1 / 2 : ℝ) * ‖∫ t : ℝ, f (t : ℂ)‖
      ≤ (1 / 2 : ℝ) * (M * Real.exp (-r * A)) :=
          mul_le_mul_of_nonneg_left hfull_bd (by norm_num)
    _ = (M / 2) * Real.exp (-r * A) := by ring

/-! ### 5. Paley-Wiener converse (exponential decay implies strip holomorphy) -/

lemma paley_wiener_converse (c : ℝ) (hc : 0 < c) (g : ℝ → ℂ)
    (hcont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t) (hg_int : Integrable g volume)
    (hdec : ∃ M : ℝ, 0 ≤ M ∧ ∀ A : ℝ, 0 ≤ A →
      ‖∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g t‖ ≤ M * Real.exp (-c * A)) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z : ℂ | |z.im| < c} ∧
      (∀ t : ℝ, G (t : ℂ) = g t) := by
  rcases hdec with ⟨M, hM, hdec⟩
  have hFg_bd : ∀ w : ℝ, ‖𝓕 g w‖ ≤ 2 * M * Real.exp (-2 * π * c * |w|) := by
    intro w
    rw [fourier_real_eq_exp]
    have h1 := even_half_line_cos heven hg_int (-2 * π * w)
    have h2 : ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * g t =
        2 * ∫ t : ℝ in Ioi 0, (Real.cos (2 * π * |w| * t) : ℂ) * g t := by
      have hc1 : ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * g t =
          ∫ t : ℝ, Complex.exp (Complex.I * ((-2 * π * w : ℝ) : ℂ) * (t : ℂ)) * g t :=
        integral_congr_ae (ae_of_all _ fun t => by push_cast; ring_nf)
      rw [hc1]
      have h3 : ∫ t : ℝ, Complex.exp (Complex.I * ((-2 * π * w : ℝ) : ℂ) * (t : ℂ)) * g t =
          2 * ∫ t : ℝ in Ioi 0, (Real.cos (-2 * π * w * t) : ℂ) * g t := by
        linear_combination -2 * h1
      rw [h3]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1; congr 1
      rcases le_or_gt 0 w with hw | hw
      · rw [abs_of_nonneg hw, show -2 * π * w * t = -(2 * π * w * t) by ring, Real.cos_neg]
      · rw [abs_of_neg hw]; congr 1; ring
    rw [h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖∫ t : ℝ in Ioi 0, (Real.cos (2 * π * |w| * t) : ℂ) * g t‖
        ≤ 2 * (M * Real.exp (-c * (2 * π * |w|))) :=
            mul_le_mul_of_nonneg_left (hdec (2 * π * |w|) (by positivity)) (by norm_num)
      _ = 2 * M * Real.exp (-2 * π * c * |w|) := by rw [← mul_assoc]; congr 2; ring
  have hFg_cont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg_int
  have hFg_int : Integrable (𝓕 g) volume :=
    ((integrable_exp_neg_abs (by positivity : 0 < 2 * π * c)).const_mul (2 * M)).mono'
      hFg_cont.aestronglyMeasurable (ae_of_all _ fun w => (hFg_bd w).trans_eq (by congr 2; ring))
  let G : ℂ → ℂ := fun z => ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (w : ℂ) * z) * 𝓕 g w
  refine ⟨G, ?_, ?_⟩
  · intro z₀ hz₀
    simp only [mem_ofPred_eq] at hz₀
    let r : ℝ := (|z₀.im| + c) / 2
    have hzr : |z₀.im| < r := by dsimp [r]; linarith
    have hrc : r < c := by dsimp [r]; linarith
    let δ : ℝ := r - |z₀.im|
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let α : ℝ := 2 * π * (c - r)
    have hα : 0 < α := by dsimp [α]; positivity
    let F : ℂ → ℝ → ℂ := fun z w => Complex.exp (2 * π * Complex.I * (w : ℂ) * z) * 𝓕 g w
    let F' : ℂ → ℝ → ℂ := fun z w =>
      (2 * π * Complex.I * (w : ℂ)) * Complex.exp (2 * π * Complex.I * (w : ℂ) * z) * 𝓕 g w
    let bound : ℝ → ℝ := fun w =>
      (2 * M * (2 * π * (2 / α))) * Real.exp (-(α / 2) * |w|)
    have him_le : ∀ z ∈ Metric.ball z₀ δ, |z.im| ≤ r := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hsub : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      have htri : |z.im| - |z₀.im| ≤ |z.im - z₀.im| := abs_sub_abs_le_abs_sub z.im z₀.im
      dsimp only [δ] at hz
      linarith
    have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := fun z =>
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal
        |>.mul continuous_const)).mul hFg_cont).aestronglyMeasurable
    have hF_int : Integrable (F z₀) volume :=
      ((integrable_exp_neg_abs hα).const_mul (2 * M)).mono' (hF_meas z₀) (ae_of_all _ fun w => by
        rw [norm_mul, Complex.norm_exp,
          show (2 * π * Complex.I * (w : ℂ) * z₀).re = -2 * π * w * z₀.im by
            simp [mul_assoc, Complex.mul_re, Complex.mul_im] ]
        have he1 : -2 * π * w * z₀.im ≤ 2 * π * r * |w| := by
          have h1 : -w * z₀.im ≤ |w| * r := by
            calc -w * z₀.im ≤ |-w * z₀.im| := le_abs_self _
              _ = |w| * |z₀.im| := by rw [abs_mul, abs_neg]
              _ ≤ |w| * r := mul_le_mul_of_nonneg_left hzr.le (abs_nonneg w)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π)
          linarith
        calc Real.exp (-2 * π * w * z₀.im) * ‖𝓕 g w‖
            ≤ Real.exp (2 * π * r * |w|) * (2 * M * Real.exp (-2 * π * c * |w|)) :=
                mul_le_mul (Real.exp_le_exp.mpr he1) (hFg_bd w) (norm_nonneg _) (Real.exp_pos _).le
          _ = 2 * M * Real.exp (2 * π * r * |w| + (-2 * π * c * |w|)) := by rw [Real.exp_add]; ring
          _ = 2 * M * Real.exp (-α * |w|) := by congr 2; dsimp [α]; ring)
    have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
      ((((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal
          |>.mul continuous_const))).mul hFg_cont)).aestronglyMeasurable
    have h_bound : ∀ᵐ w : ℝ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z w‖ ≤ bound w := ae_of_all _ fun w z hz => by
      have hzim := him_le z hz
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
        show (2 * π * Complex.I * (w : ℂ) * z).re = -2 * π * w * z.im by
          simp [mul_assoc, Complex.mul_re, Complex.mul_im] ]
      have hnm : ‖(2 : ℂ) * (π : ℂ) * Complex.I‖ = 2 * π := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      rw [hnm, Complex.norm_real, Real.norm_eq_abs]
      have he1 : -2 * π * w * z.im ≤ 2 * π * r * |w| := by
        have h1 : -w * z.im ≤ |w| * r := by
          calc -w * z.im ≤ |-w * z.im| := le_abs_self _
            _ = |w| * |z.im| := by rw [abs_mul, abs_neg]
            _ ≤ |w| * r := mul_le_mul_of_nonneg_left hzim (abs_nonneg w)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π)
        linarith
      have hw_exp : |w| * Real.exp (-(α / 2) * |w|) ≤ 2 / α := by
        have hle := Real.add_one_le_exp (α / 2 * |w|)
        have hp : 0 < Real.exp (α / 2 * |w|) := Real.exp_pos _
        rw [show -(α / 2) * |w| = -(α / 2 * |w|) by ring, Real.exp_neg]
        calc |w| * (Real.exp (α / 2 * |w|))⁻¹
            ≤ |w| * (α / 2 * |w| + 1)⁻¹ := by
                gcongr
          _ ≤ 2 / α := by
                rw [mul_inv_le_iff₀ (by positivity)]
                field_simp [hα.ne']; linarith
      calc 2 * π * |w| * Real.exp (-2 * π * w * z.im) * ‖𝓕 g w‖
          ≤ 2 * π * |w| * Real.exp (2 * π * r * |w|) * (2 * M * Real.exp (-2 * π * c * |w|)) := by
              have h1 := mul_le_mul (Real.exp_le_exp.mpr he1) (hFg_bd w)
                (norm_nonneg _) (Real.exp_pos _).le
              calc _ = (2 * π * |w|) * (Real.exp (-2 * π * w * z.im) * ‖𝓕 g w‖) := by ring
                _ ≤ (2 * π * |w|) * (Real.exp (2 * π * r * |w|) *
                      (2 * M * Real.exp (-2 * π * c * |w|))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = _ := by ring
        _ = 2 * M * (2 * π) * (|w| * Real.exp (-(α / 2) * |w|)) * Real.exp (-(α / 2) * |w|) := by
              have hadd : Real.exp (2 * π * r * |w|) * Real.exp (-2 * π * c * |w|) =
                  Real.exp (-(α / 2) * |w|) * Real.exp (-(α / 2) * |w|) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [α]; ring
              calc _ = 2 * M * (2 * π) * |w| *
                    (Real.exp (2 * π * r * |w|) * Real.exp (-2 * π * c * |w|)) := by ring
                _ = _ := by rw [hadd]; ring
        _ ≤ 2 * M * (2 * π) * (2 / α) * Real.exp (-(α / 2) * |w|) := by gcongr
        _ = 2 * M * (2 * π * (2 / α)) * Real.exp (-(α / 2) * |w|) := by ring
    have hbd_int : Integrable bound volume :=
      (integrable_exp_neg_abs (by positivity : 0 < α / 2)).const_mul _
    have h_diff : ∀ᵐ w : ℝ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · w) (F' z w) z :=
      ae_of_all _ fun w z _ => by
        have h1 : HasDerivAt (fun u : ℂ => 2 * π * Complex.I * (w : ℂ) * u)
            (2 * π * Complex.I * (w : ℂ)) z := by
          simpa [mul_one] using (hasDerivAt_id z).const_mul (2 * π * Complex.I * (w : ℂ))
        have h2 := h1.cexp.mul_const (𝓕 g w)
        rw [show F' z w = (Complex.exp (2 * π * Complex.I * (w : ℂ) * z) * (2 * π * Complex.I * (w : ℂ))) * 𝓕 g w by
          dsimp only [F']; ring]
        exact h2
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbd_int h_diff
    exact hres.2.differentiableAt.differentiableWithinAt
  · intro t
    have h := congrFun (hcont.fourierInv_fourier_eq hg_int hFg_int) t
    rw [fourierInv_real_eq_exp] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    push_cast; ring_nf

end OMA.P_mo_253544_c2

theorem OMA.solution : type_of% @OMA.S_mo_253544_c2.main :=
  ⟨OMA.P_mo_253544_c2.gaussian_full,
   OMA.P_mo_253544_c2.gaussian_half_cos,
   fun _ hc _ hA => OMA.P_mo_253544_c2.lorentzian_half_cos hc hA,
   OMA.P_mo_253544_c2.rapid_decay_even,
   OMA.P_mo_253544_c2.paley_wiener_forward,
   OMA.P_mo_253544_c2.paley_wiener_converse⟩
