import OMAStatements.S_mo_471718_c2
import Mathlib

namespace W471718
open MeasureTheory Complex OMA.S_mo_471718_c2

noncomputable def f (z : ℂ) : ℂ := z ^ 2 / (‖z‖ : ℂ)

lemma F_eq (k : ℕ) : F k = Prod.map f (id : (Fin k → ℝ) → (Fin k → ℝ)) := rfl

lemma f_eq (z : ℂ) : f z = ‖z‖⁻¹ • (z * z) := by
  unfold f
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm, sq]

lemma f_norm (z : ℂ) : ‖f z‖ = ‖z‖ := by
  unfold f
  rw [norm_div, norm_pow, Complex.norm_real, norm_norm, sq, mul_self_div_self]

lemma f_lip (z w : ℂ) : ‖f z - f w‖ ≤ 3 * ‖z - w‖ := by
  by_cases hz : z = 0
  · subst hz
    have : f 0 = 0 := by simp [f]
    rw [this, zero_sub, zero_sub, norm_neg, norm_neg, f_norm]
    linarith [norm_nonneg w]
  by_cases hw : w = 0
  · subst hw
    have : f 0 = 0 := by simp [f]
    rw [this, sub_zero, sub_zero, f_norm]
    linarith [norm_nonneg z]
  have hz' := norm_pos_iff.2 hz
  have hw' := norm_pos_iff.2 hw
  have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
  have hwc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
  have e : f z - f w = (z - w) * (z / ‖z‖) +
      w / ‖w‖ * ((z / ‖z‖) * ((‖w‖ : ℂ) - ‖z‖) + (z - w)) := by
    unfold f; field_simp; ring
  have u1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hz'.ne']
  have u2 : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hw'.ne']
  have h1 : ‖(‖w‖ : ℂ) - ‖z‖‖ ≤ ‖z - w‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le z w
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, u1, u2, mul_one, one_mul]
  have h2 := norm_add_le (z / (‖z‖ : ℂ) * ((‖w‖ : ℂ) - ‖z‖)) (z - w)
  rw [norm_mul, u1, one_mul] at h2
  linarith

lemma f_der (z : ℂ) (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L z ∧ LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = 2 := by
  have hz' := norm_pos_iff.2 hz
  have hN : HasFDerivAt (fun y : ℂ => ‖y‖) ((1 / (2 * √(‖z‖ ^ 2))) • (2 • (innerSL ℝ z))) z := by
    have h := ((hasStrictFDerivAt_norm_sq (F := ℂ) z).hasFDerivAt).sqrt (by positivity)
    simpa [Real.sqrt_sq] using h
  have hI := (hasDerivAt_inv hz'.ne').comp_hasFDerivAt z hN
  have hm := (hasFDerivAt_id (𝕜 := ℝ) z).mul (hasFDerivAt_id (𝕜 := ℝ) z)
  have h := hI.smul hm
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_)), ?_⟩
  · rw [f_eq]; rfl
  · have hs : ‖z‖⁻¹ ^ 2 * (z.re ^ 2 + z.im ^ 2) = 1 := by
      have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← this]; field_simp
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    rw [Real.sqrt_sq hz'.le]
    have e1 : (1 : ℝ) / (2 * ‖z‖) = ‖z‖⁻¹ / 2 := by field_simp
    have e0 : ((fun y : ℝ => y⁻¹) ∘ norm) z = ‖z‖⁻¹ := rfl
    have e2 : (‖z‖ ^ 2)⁻¹ = ‖z‖⁻¹ ^ 2 := by rw [inv_pow]
    have gi : ∀ x : ℂ, (innerSL ℝ z) x = z.re * x.re + z.im * x.im := by
      intro x
      rw [innerSL_apply_apply, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    clear hN hI hm h
    generalize innerSL ℝ z = G at *
    simp only [e0, e1, e2]
    generalize ‖z‖⁻¹ = i at *
    have ei : ((i : ℂ) ^ 2).re = i ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have ei' : ((i : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simp [gi, Complex.mul_re, Complex.mul_im, ei, ei']
    generalize z.re = a at *
    generalize z.im = b at *
    linear_combination (4 - 2 * (i ^ 2 * (a ^ 2 + b ^ 2) + 1)) * hs

end W471718

open W471718 MeasureTheory OMA.S_mo_471718_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_471718_c2.main := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
    rw [F_eq, Prod.dist_eq, Prod.dist_eq]
    have h1 : dist (f p.1) (f q.1) ≤ 3 * dist p.1 q.1 := by
      rw [dist_eq_norm, dist_eq_norm]; exact f_lip _ _
    have h3 : (0 : ℝ) ≤ dist p.2 q.2 := dist_nonneg
    refine max_le (h1.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · show dist p.2 q.2 ≤ 3 * _
      have := le_max_right (dist p.1 q.1) (dist p.2 q.2)
      linarith
  · have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]; simp
    have h1 : ∀ᵐ p : ℂ × (Fin k → ℝ), p.1 ≠ 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℂ))
        (ν := (volume : Measure (Fin k → ℝ)))).ae h0
    filter_upwards [h1] with p hp
    obtain ⟨L, hL, hd⟩ := f_der p.1 hp
    have h2 : HasFDerivAt (F k) (L.prodMap (ContinuousLinearMap.id ℝ (Fin k → ℝ))) p := by
      rw [F_eq]; exact hL.prodMap p (hasFDerivAt_id p.2)
    refine ⟨h2.differentiableAt, ?_⟩
    rw [h2.fderiv]
    show LinearMap.det (LinearMap.prodMap (L : ℂ →ₗ[ℝ] ℂ)
      (LinearMap.id : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))) = (2 : ℝ)
    rw [LinearMap.det_prodMap, hd, LinearMap.det_id, mul_one]
  · intro w U hU hinj
    have hc : Filter.Tendsto (fun t : ℝ => ((t : ℂ), w)) (nhds 0) (nhds ((0 : ℂ), w)) := by
      have : Continuous (fun t : ℝ => ((t : ℂ), w)) := by fun_prop
      simpa using this.tendsto 0
    have hc' : Filter.Tendsto (fun t : ℝ => (((-t : ℝ) : ℂ), w)) (nhds 0) (nhds ((0 : ℂ), w)) := by
      have : Continuous (fun t : ℝ => (((-t : ℝ) : ℂ), w)) := by fun_prop
      simpa using this.tendsto 0
    have h1 := ((hc.eventually hU).and (hc'.eventually hU))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨h3, h4⟩ := h2 (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
    have h5 := hinj h3 h4 (by simp [F])
    have h6 : ((ε / 2 : ℝ) : ℂ) = ((-(ε / 2) : ℝ) : ℂ) := congrArg Prod.fst h5
    have h7 := Complex.ofReal_injective h6
    linarith
