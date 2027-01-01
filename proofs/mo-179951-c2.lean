import OMAStatements.S_mo_179951_c2
import Mathlib

namespace W0_179951

open Complex OMA.S_mo_179951_c2

lemma kernel_eq (a r : ℝ) (ha : 0 < a) (hr : r ≠ 0) :
    kernel a r = (Complex.exp (((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I) - 1) /
      (((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr2 : (2 * Real.pi * r : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hr
  have hc : (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr2) Complex.I_ne_zero
  have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := a) hc
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [kernel]
  rw [show (fun u : ℝ => Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ))) =
      (fun u : ℝ => Complex.exp ((((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) * (u : ℂ))) from rfl]
  rw [hint]
  have hθ : (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) * (a : ℂ)
      = ((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hθ]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hθ2 : ((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I
      = (a : ℂ) * ((((2 * Real.pi * r : ℝ) : ℂ)) * Complex.I) := by
    push_cast; ring
  rw [hθ2]
  field_simp

lemma norm_sq_exp_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq]
  rw [Complex.exp_mul_I]
  simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq θ]

end W0_179951

theorem OMA.solution : type_of% @OMA.S_mo_179951_c2.main := by
  intro a ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hform : ∀ r : ℝ, r ≠ 0 → OMA.S_mo_179951_c2.deficit a r =
      Real.sin (Real.pi * a * r) ^ 2 / (Real.pi * a * r) ^ 2 := by
    intro r hr
    have hk := W0_179951.kernel_eq a r ha0 hr
    have hθ : (0 : ℝ) < Real.pi * a * |r| := by positivity
    rw [OMA.S_mo_179951_c2.deficit, hk, norm_div, div_pow,
      W0_179951.norm_sq_exp_sub_one (2 * Real.pi * r * a)]
    have hden : ‖((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I‖ ^ 2 = (2 * Real.pi * a * r) ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [hden]
    have hcos : 2 - 2 * Real.cos (2 * Real.pi * r * a)
        = 4 * Real.sin (Real.pi * a * r) ^ 2 := by
      have h2 : (2 : ℝ) * Real.pi * r * a = 2 * (Real.pi * a * r) := by ring
      rw [h2, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * a * r)]
    rw [hcos]
    have hne : (Real.pi * a * r) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hform, ?_, ?_⟩
  · intro u
    unfold OMA.S_mo_179951_c2.symbol
    split
    · constructor
      · positivity
      · rw [div_le_one ha0]; exact ha
    · norm_num
  · rw [OMA.S_mo_179951_c2.kernel]
    norm_num
    exact inv_mul_cancel₀ ha'
  · intro r hr; exact W0_179951.kernel_eq a r ha0 hr
  · intro m hm
    have hmr : ((m : ℝ) / a) ≠ 0 := by
      have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact div_ne_zero this ha0.ne'
    rw [hform _ hmr]
    have : Real.pi * a * ((m : ℝ) / a) = (m : ℝ) * Real.pi := by field_simp
    rw [this, Real.sin_int_mul_pi]
    simp
  · intro r hr
    rw [hform r hr]
    have hne : (0 : ℝ) < (Real.pi * a * r) ^ 2 := by positivity
    rw [div_le_div_iff₀ hne (by positivity)]
    nlinarith [Real.sin_sq_le_one (Real.pi * a * r), Real.sin_sq_add_cos_sq (Real.pi * a * r),
      sq_nonneg (Real.sin (Real.pi * a * r)), sq_nonneg (Real.pi * a * r)]
