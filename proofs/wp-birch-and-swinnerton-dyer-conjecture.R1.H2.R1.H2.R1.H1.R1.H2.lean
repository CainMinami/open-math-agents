import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy Vertical Contour-Shift Independence for Inverse Mellin Transforms (`...R1.H1.R1.H2`)

Proves `OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H1_R1.H2`:
for any entire function `Λ : ℂ → ℂ` satisfying uniform quadratic vertical-strip decay
`‖Λ s‖ ≤ C / (1 + s.im ^ 2)` on every strip `a ≤ s.re ≤ b`, the inverse Mellin transform
`mellinInv σ Λ t` (`t > 0`) is independent of the vertical line `σ : ℝ`.

Proof via `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on `[σ₁, σ₂] × [-T, T]`,
bounding the horizontal top/bottom segments by `O(1 / (1 + T ^ 2)) → 0` and taking `T → ∞` via
`MeasureTheory.intervalIntegral_tendsto_integral`.
-/

namespace OMA.BSDMellinShiftProof

open Real Complex Set MeasureTheory Filter
open scoped Topology Interval

private lemma norm_ofReal_cpow_neg_le_max {t : ℝ} (ht : 0 < t) {σ₁ σ₂ x : ℝ}
    (h1 : σ₁ ≤ x) (h2 : x ≤ σ₂) (y : ℝ) :
    ‖(t : ℂ) ^ (-(x + y * I))‖ ≤ max (t ^ (-σ₁)) (t ^ (-σ₂)) := by
  have hnorm : ‖(t : ℂ) ^ (-(x + y * I))‖ = t ^ (-x) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    congr 1
    simp
  rw [hnorm]
  by_cases ht1 : 1 ≤ t
  · calc t ^ (-x) ≤ t ^ (-σ₁) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      _ ≤ max (t ^ (-σ₁)) (t ^ (-σ₂)) := le_max_left _ _
  · have hlt : t ≤ 1 := le_of_not_ge ht1
    calc t ^ (-x) ≤ t ^ (-σ₂) := Real.rpow_le_rpow_of_exponent_ge ht hlt (by linarith)
      _ ≤ max (t ^ (-σ₁)) (t ^ (-σ₂)) := le_max_right _ _

private lemma integrable_vertical_weighted (Λ : ℂ → ℂ) (hdiff : Differentiable ℂ Λ)
    (hdecay : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C / (1 + s.im ^ 2)) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ => (t : ℂ) ^ (-(σ + y * I)) * Λ (σ + y * I)) := by
  obtain ⟨C, hC⟩ := hdecay σ σ
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hcont : Continuous (fun y : ℝ => (t : ℂ) ^ (-(σ + y * I)) * Λ (σ + y * I)) := by
    have h1 : Continuous (fun y : ℝ => (t : ℂ) ^ (-(σ + y * I))) := by
      have hce : (fun y : ℝ => (t : ℂ) ^ (-(σ + y * I))) =
          fun y : ℝ => Complex.exp (Complex.log (t : ℂ) * (-(σ + y * I))) := by
        ext y; exact Complex.cpow_def_of_ne_zero htne _
      rw [hce]
      exact Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg))
    have h2 : Continuous (fun y : ℝ => Λ (σ + y * I)) :=
      hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact h1.mul h2
  refine (integrable_inv_one_add_sq.const_mul (t ^ (-σ) * max C 0)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hre : (-(σ + y * I)).re = -σ := by simp
  rw [hre]
  have h1 := hC (σ + y * I) (by simp) (by simp)
  have him : ((σ : ℂ) + y * I).im = y := by simp
  rw [him] at h1
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hle : ‖Λ (σ + y * I)‖ ≤ max C 0 * (1 + y ^ 2)⁻¹ := by
    calc ‖Λ (σ + y * I)‖ ≤ C / (1 + y ^ 2) := h1
      _ ≤ max C 0 / (1 + y ^ 2) := div_le_div_of_nonneg_right (le_max_left C 0) hpos.le
      _ = max C 0 * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _
  calc t ^ (-σ) * ‖Λ (σ + y * I)‖ ≤ t ^ (-σ) * (max C 0 * (1 + y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos ht _).le
    _ = t ^ (-σ) * max C 0 * (1 + y ^ 2)⁻¹ := by ring

private lemma mellinInv_shift_le (Λ : ℂ → ℂ) (hdiff : Differentiable ℂ Λ)
    (hdecay : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C / (1 + s.im ^ 2)) {σ₁ σ₂ t : ℝ} (hσ : σ₁ ≤ σ₂) (ht : 0 < t) :
    mellinInv σ₁ Λ t = mellinInv σ₂ Λ t := by
  let g : ℂ → ℂ := fun z => (t : ℂ) ^ (-z) * Λ z
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hg_diff : Differentiable ℂ g := by
    have hpow : Differentiable ℂ (fun z : ℂ => (t : ℂ) ^ (-z)) := by
      have hce : (fun z : ℂ => (t : ℂ) ^ (-z)) = fun z : ℂ => Complex.exp (Complex.log (t : ℂ) * (-z)) := by
        ext z; exact Complex.cpow_def_of_ne_zero htne _
      rw [hce]
      exact (differentiable_const _ |>.mul differentiable_id.neg).cexp
    exact hpow.mul hdiff
  obtain ⟨C, hC⟩ := hdecay σ₁ σ₂
  let M : ℝ := max (t ^ (-σ₁)) (t ^ (-σ₂)) * max C 0
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ max (t ^ (-σ₁)) (t ^ (-σ₂)) := le_trans (Real.rpow_pos_of_pos ht _).le (le_max_left _ _)
    exact mul_nonneg this (le_max_right C 0)
  have hhoriz : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..σ₂, g (x + (sgn * T) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun T : ℝ => (M * |σ₂ - σ₁|) * (1 + T ^ 2)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
      have hbound : ∀ x ∈ Set.uIoc σ₁ σ₂, ‖g (x + (sgn * T) * I)‖ ≤ M * (1 + T ^ 2)⁻¹ := by
        intro x hx
        rw [Set.uIoc_of_le hσ] at hx
        have hx1 : σ₁ ≤ x := hx.1.le
        have hx2 : x ≤ σ₂ := hx.2
        change ‖(t : ℂ) ^ (-(x + (sgn * T) * I)) * Λ (x + (sgn * T) * I)‖ ≤ _
        rw [norm_mul]
        have hp := norm_ofReal_cpow_neg_le_max ht hx1 hx2 (sgn * T)
        rw [Complex.ofReal_mul] at hp
        have hΛ := hC (x + (sgn * T) * I) (by simp [hx1]) (by simp [hx2])
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
          sub_zero] at hΛ
        have hsq : (sgn * T) ^ 2 = T ^ 2 := by
          rcases hsgn with rfl | rfl <;> ring
        rw [hsq] at hΛ
        have hpos : 0 < 1 + T ^ 2 := by positivity
        have hΛ' : ‖Λ (x + (sgn * T) * I)‖ ≤ max C 0 * (1 + T ^ 2)⁻¹ := by
          calc ‖Λ (x + (sgn * T) * I)‖ ≤ C / (1 + T ^ 2) := hΛ
            _ ≤ max C 0 / (1 + T ^ 2) := div_le_div_of_nonneg_right (le_max_left C 0) hpos.le
            _ = max C 0 * (1 + T ^ 2)⁻¹ := div_eq_mul_inv _ _
        calc ‖(t : ℂ) ^ (-(x + (sgn * T) * I))‖ * ‖Λ (x + (sgn * T) * I)‖
            ≤ max (t ^ (-σ₁)) (t ^ (-σ₂)) * (max C 0 * (1 + T ^ 2)⁻¹) :=
              mul_le_mul hp hΛ' (norm_nonneg _)
                (le_trans (Real.rpow_pos_of_pos ht _).le (le_max_left _ _))
          _ = M * (1 + T ^ 2)⁻¹ := by ring
      calc ‖∫ x : ℝ in σ₁..σ₂, g (x + (sgn * T) * I)‖
          ≤ (M * (1 + T ^ 2)⁻¹) * |σ₂ - σ₁| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ = (M * |σ₂ - σ₁|) * (1 + T ^ 2)⁻¹ := by ring
    · have hsq_top : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hinv : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq_top
      simpa using hinv.const_mul (M * |σ₂ - σ₁|)
  have hbot_lim : Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..σ₂, g (x + (-T) * I)) atTop (𝓝 0) := by
    simpa [neg_one_mul] using hhoriz (-1) (Or.inr rfl)
  have htop_lim : Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..σ₂, g (x + T * I)) atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz 1 (Or.inl rfl)
  have hint1 : Integrable (fun y : ℝ => g (σ₁ + y * I)) :=
    integrable_vertical_weighted Λ hdiff hdecay σ₁ ht
  have hint2 : Integrable (fun y : ℝ => g (σ₂ + y * I)) :=
    integrable_vertical_weighted Λ hdiff hdecay σ₂ ht
  have hv1_lim : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, g (σ₁ + y * I)) atTop
      (𝓝 (∫ y : ℝ, g (σ₁ + y * I))) :=
    intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have hv2_lim : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, g (σ₂ + y * I)) atTop
      (𝓝 (∫ y : ℝ, g (σ₂ + y * I))) :=
    intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hzero : ∀ T : ℝ,
      (∫ x : ℝ in σ₁..σ₂, g (x + (-T) * I)) - (∫ x : ℝ in σ₁..σ₂, g (x + T * I)) +
        I • (∫ y : ℝ in (-T)..T, g (σ₂ + y * I)) -
        I • (∫ y : ℝ in (-T)..T, g (σ₁ + y * I)) = 0 := by
    intro T
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      (σ₁ + ((-T : ℝ) : ℂ) * I) (σ₂ + (T : ℂ) * I) hg_diff.differentiableOn
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, neg_zero] using hc
  have hlim_comb : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in σ₁..σ₂, g (x + (-T) * I)) - (∫ x : ℝ in σ₁..σ₂, g (x + T * I)) +
        I • (∫ y : ℝ in (-T)..T, g (σ₂ + y * I)) -
        I • (∫ y : ℝ in (-T)..T, g (σ₁ + y * I))) atTop
      (𝓝 (0 - 0 + I • (∫ y : ℝ, g (σ₂ + y * I)) - I • (∫ y : ℝ, g (σ₁ + y * I)))) :=
    (((hbot_lim.sub htop_lim).add (hv2_lim.const_smul I)).sub (hv1_lim.const_smul I))
  have hlim_zero : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in σ₁..σ₂, g (x + (-T) * I)) - (∫ x : ℝ in σ₁..σ₂, g (x + T * I)) +
        I • (∫ y : ℝ in (-T)..T, g (σ₂ + y * I)) -
        I • (∫ y : ℝ in (-T)..T, g (σ₁ + y * I))) atTop (𝓝 0) := by
    simpa only [hzero] using tendsto_const_nhds
  have heq0 : 0 - 0 + I • (∫ y : ℝ, g (σ₂ + y * I)) - I • (∫ y : ℝ, g (σ₁ + y * I)) = 0 :=
    tendsto_nhds_unique hlim_comb hlim_zero
  simp only [sub_self, zero_add, smul_eq_mul, sub_eq_zero] at heq0
  have hint_eq : (∫ y : ℝ, g (σ₁ + y * I)) = ∫ y : ℝ, g (σ₂ + y * I) :=
    (mul_left_cancel₀ Complex.I_ne_zero heq0).symm
  unfold mellinInv
  simp only [smul_eq_mul]
  congr 1

theorem main_h2 :
    OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro Λ hdiff hdecay σ₁ σ₂ t ht
  rcases le_total σ₁ σ₂ with hle | hle
  · exact mellinInv_shift_le Λ hdiff hdecay hle ht
  · exact (mellinInv_shift_le Λ hdiff hdecay hle ht).symm

end OMA.BSDMellinShiftProof

theorem OMA.solution :
    OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.BSDMellinShiftProof.main_h2
