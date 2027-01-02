import OMAStatements.S_arxiv_1812_05715_c2
import Mathlib

namespace AnCont
open Filter MeasureTheory Set Complex OMA.S_arxiv_1812_05715_c2
open scoped Topology

noncomputable def ff (t : ℝ) (w : ℂ) : ℂ := cexp (I * t * w) / ((Real.sqrt Real.pi : ℂ) * (w + I))

lemma norm_exp (t : ℝ) (w : ℂ) : ‖cexp (I * t * w)‖ = Real.exp (-(t * w.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma wI_ne {w : ℂ} (hw : 0 ≤ w.im) : w + I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

lemma norm_wI {w : ℂ} (hw : 0 ≤ w.im) : 1 + w.im ≤ ‖w + I‖ := by
  have : (w + I).im = w.im + 1 := by simp
  have h := Complex.abs_im_le_norm (w + I)
  rw [this, abs_of_nonneg (by linarith)] at h
  linarith

lemma ff_sq {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖ff t w‖ ^ 2 = Real.exp (-(2 * t * w.im)) / (Real.pi * ‖w + I‖ ^ 2) := by
  unfold ff
  rw [norm_div, norm_mul, AnCont.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

lemma ff_sq_le {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖ff t w‖ ^ 2 ≤ Real.exp (-(2 * t * w.im)) / Real.pi := by
  rw [ff_sq ht hw]
  have h1 := norm_wI hw
  have h2 : 1 ≤ ‖w + I‖ ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le h2)

lemma ff_hardy {t : ℝ} (ht : 0 ≤ t) : InHardyUnitBall (ff t) := by
  refine ⟨?_, fun y hy => ?_⟩
  · intro w hw
    have hw' : 0 ≤ w.im := le_of_lt hw
    unfold ff
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) ?_
    exact mul_ne_zero (by simp [Real.sqrt_ne_zero', Real.pi_pos]) (wI_ne hw')
  · have hb : ∀ x : ℝ, ‖ff t ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
      intro x
      set w : ℂ := (x : ℂ) + (y : ℂ) * I with hw
      have him : w.im = y := by simp [hw]
      have hre : w.re = x := by simp [hw]
      rw [ff_sq ht (by rw [him]; exact hy.le)]
      have h1 : ‖w + I‖ ^ 2 = x ^ 2 + (y + 1) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [hw]; ring
      rw [h1, him]
      have h2 : Real.exp (-(2 * t * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h3 : 1 + x ^ 2 ≤ x ^ 2 + (y + 1) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp (-(2 * t * y)) ≤ 1 := h2
        _ = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ * (Real.pi * (1 + x ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    calc (∫⁻ x : ℝ, ENNReal.ofReal (‖ff t ((x : ℂ) + (y : ℂ) * I)‖ ^ 2))
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.pi⁻¹ * (1 + x ^ 2)⁻¹) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)
      _ = ENNReal.ofReal (∫ x : ℝ, Real.pi⁻¹ * (1 + x ^ 2)⁻¹) := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _)
            (ae_of_all _ fun x => by positivity)]
      _ = 1 := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_pos.ne',
            ENNReal.ofReal_one]

end AnCont

open AnCont Filter MeasureTheory Set Complex OMA.S_arxiv_1812_05715_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05715_c2.main := by
  intro γ hγ z hz m hm hzm
  have hz0 : 0 < z.im := hz
  have hm0 : 0 < m := hz0.trans hzm
  -- bound on the speed
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hγ.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  set K : ℝ := max (max B 0 / Real.pi) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set b := z.im / m with hb
  set c : ℝ := K ^ (-(b / 2)) / (Real.sqrt Real.pi * ‖z + I‖) with hc
  have hzI : 0 < ‖z + I‖ := norm_pos_iff.2 (wI_ne hz0.le)
  refine ⟨c, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  have he0 := hε.1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Real.log K - 2 * Real.log ε) / (2 * m) := ⟨_, rfl⟩
  have hlogε : Real.log ε < 0 := Real.log_neg he0 hε.2
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg (by linarith) (by linarith)
  have hexp : Real.exp (-(2 * t * m)) = ε ^ 2 / K := by
    have : -(2 * t * m) = 2 * Real.log ε - Real.log K := by rw [ht]; field_simp; ring
    rw [this, Real.exp_sub, Real.exp_log hK0, show 2 * Real.log ε = Real.log (ε ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hcurve : curveNormSq γ (ff t) ≤ ENNReal.ofReal (ε ^ 2) := by
    unfold curveNormSq
    have hae : ∀ᵐ s ∂(volume.restrict (Icc (0:ℝ) 1)),
        ENNReal.ofReal (‖ff t (γ s)‖ ^ 2 * ‖deriv γ s‖) ≤ ENNReal.ofReal (ε ^ 2) := by
      have h0 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0:ℝ) 1)), s ≠ 0 := ae_restrict_of_ae (by simp [ae_iff])
      have h1 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0:ℝ) 1)), s ≠ 1 := ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem measurableSet_Icc, h0, h1] with s hs hs0 hs1
      have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
      have hd : deriv γ s = derivWithin γ (Icc 0 1) s :=
        (derivWithin_of_mem_nhds (Icc_mem_nhds hsI.1 hsI.2)).symm
      have hBs : ‖deriv γ s‖ ≤ max B 0 := by rw [hd]; exact (hB s hs).trans (le_max_left _ _)
      have him : m ≤ (γ s).im := hm s hs
      have h2 := ff_sq_le ht0 (w := γ s) (by linarith)
      have h3 : Real.exp (-(2 * t * (γ s).im)) ≤ Real.exp (-(2 * t * m)) :=
        Real.exp_le_exp.2 (by nlinarith)
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖ff t (γ s)‖ ^ 2 * ‖deriv γ s‖ ≤ (Real.exp (-(2 * t * m)) / Real.pi) * max B 0 := by
            apply mul_le_mul _ hBs (norm_nonneg _) (by positivity)
            exact h2.trans (div_le_div_of_nonneg_right h3 Real.pi_pos.le)
        _ = ε ^ 2 * (max B 0 / Real.pi / K) := by rw [hexp]; field_simp
        _ ≤ ε ^ 2 * 1 := by
            gcongr
            rw [div_le_one hK0]; exact le_max_left _ _
        _ = ε ^ 2 := mul_one _
    calc (∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal (‖ff t (γ s)‖ ^ 2 * ‖deriv γ s‖))
        ≤ ∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal (ε ^ 2) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (ε ^ 2) := by simp
  have hval : ‖ff t z‖ = c * ε ^ b := by
    have h1 := ff_sq ht0 hz0.le
    have h2 : ‖ff t z‖ = Real.exp (-(t * z.im)) / (Real.sqrt Real.pi * ‖z + I‖) := by
      unfold ff
      rw [norm_div, norm_mul, AnCont.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have e : -(t * z.im) = Real.log K * (-(b / 2)) + Real.log ε * b := by
      rw [ht, hb]; field_simp; ring
    have e2 : Real.exp (-(t * z.im)) = K ^ (-(b / 2)) * ε ^ b := by
      rw [e, Real.exp_add, Real.rpow_def_of_pos hK0, Real.rpow_def_of_pos he0]
    rw [h2, e2, hc, div_mul_eq_mul_div]
  rw [← hval]
  unfold optimalValue
  exact le_iSup₂ (f := fun (f : ℂ → ℂ) (_ : InHardyUnitBall f ∧ curveNormSq γ f ≤ ENNReal.ofReal (ε ^ 2)) =>
    ENNReal.ofReal ‖f z‖) (ff t) ⟨ff_hardy ht0, hcurve⟩
