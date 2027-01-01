import OMAStatements.S_mo_297175_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-297175-c2.lean (declaration OMA.S_mo_297175_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Uniqueness: two elements of L² a.e. equal to the same function are equal. Existence:
-- ξ ↦ mild F t ξ is measurable (joint measurability of the integrand). For 0 < s ≤ t the kernel
-- lies in (0, 1], so ‖mild F t ξ‖ ≤ ∫_{(0,t]} |F s ξ| ds ≤ √t (∫_{(0,t]} |F s ξ|² ds)^{1/2}
-- (Hölder). Squaring, integrating in ξ and exchanging the integrals (Tonelli):
-- ‖mild F t‖₂² ≤ t ∫_{(0,t]} ‖F s‖₂² ds ≤ t ∫_{[0,∞)} ‖F s‖₂² ds < ∞ by the mixed-norm hypothesis.
-- (Same Cauchy-Schwarz and Tonelli argument as in review issue #295262.)

namespace W60mo297175

open MeasureTheory Set ENNReal

theorem sq_eLpNorm_two {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ofNat_ne_top]
  simp only [toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

end W60mo297175

open MeasureTheory Set ENNReal W60mo297175 OMA.S_mo_297175_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_297175_c2.main := by
  intro F hF _ hFs hFL t ht
  set μt : Measure ℝ := volume.restrict (Ioc 0 t) with hμt
  have hmild : mild F t = fun ξ => ∫ s, Real.exp (-((t-s)*ξ^2)) * F s ξ ∂μt := by
    funext ξ; rw [mild, intervalIntegral.integral_of_le ht.le]
  have hjoint : StronglyMeasurable
      (Function.uncurry fun s ξ : ℝ => Real.exp (-((t-s)*ξ^2)) * F s ξ) := by
    apply Measurable.stronglyMeasurable
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (-((t-p.1)*p.2^2))).mul hF
  have hmeas : StronglyMeasurable (mild F t) := by
    rw [hmild]; exact hjoint.integral_prod_left
  -- pointwise bound
  have hpt : ∀ ξ, ‖mild F t ξ‖ₑ ≤ eLpNorm (fun s => F s ξ) 2 μt * ENNReal.ofReal t ^ (1/2 : ℝ) := by
    intro ξ
    rw [hmild]
    calc ‖∫ s, Real.exp (-((t-s)*ξ^2)) * F s ξ ∂μt‖ₑ
        ≤ ∫⁻ s, ‖Real.exp (-((t-s)*ξ^2)) * F s ξ‖ₑ ∂μt := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s, ‖F s ξ‖ₑ ∂μt := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [enorm_mul]
          have h1 : ‖Real.exp (-((t-s)*ξ^2))‖ₑ ≤ 1 := by
            rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg ξ))))
          calc ‖Real.exp (-((t-s)*ξ^2))‖ₑ * ‖F s ξ‖ₑ ≤ 1 * ‖F s ξ‖ₑ := by gcongr
            _ = ‖F s ξ‖ₑ := one_mul _
      _ = eLpNorm (fun s => F s ξ) 1 μt := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm (fun s => F s ξ) 2 μt *
            μt univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
            hF.of_uncurry_right.aestronglyMeasurable
      _ = eLpNorm (fun s => F s ξ) 2 μt * ENNReal.ofReal t ^ (1/2 : ℝ) := by
          rw [hμt, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
          norm_num
  have hsq : ∀ ξ, ‖mild F t ξ‖ₑ ^ 2 ≤ (∫⁻ s, ‖F s ξ‖ₑ ^ 2 ∂μt) * ENNReal.ofReal t := by
    intro ξ
    calc ‖mild F t ξ‖ₑ ^ 2
        ≤ (eLpNorm (fun s => F s ξ) 2 μt * ENNReal.ofReal t ^ (1/2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ zero_le (hpt ξ) 2
      _ = (∫⁻ s, ‖F s ξ‖ₑ ^ 2 ∂μt) * ENNReal.ofReal t := by
          rw [mul_pow, sq_eLpNorm_two, ← ENNReal.rpow_two (ENNReal.ofReal t ^ (1/2 : ℝ)),
            ← ENNReal.rpow_mul]
          norm_num
  -- the mixed-norm hypothesis
  have hfin : ∫⁻ s in Ici 0, eLpNorm (F s) 2 volume ^ 2 < ∞ := by
    have h1 := (ENNReal.pow_ne_top (n := 2) hFL.eLpNorm_ne_top).lt_top
    rw [sq_eLpNorm_two] at h1
    refine lt_of_le_of_lt (le_of_eq ?_) h1
    refine lintegral_congr fun s => ?_
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFs s).eLpNorm_ne_top]
  have hswap : ∫⁻ ξ, ∫⁻ s, ‖F s ξ‖ₑ ^ 2 ∂μt = ∫⁻ s, (∫⁻ ξ, ‖F s ξ‖ₑ ^ 2) ∂μt := by
    refine lintegral_lintegral_swap ?_
    exact ((hF.comp measurable_swap).enorm.pow_const 2).aemeasurable
  have hint : ∫⁻ ξ, ‖mild F t ξ‖ₑ ^ 2 < ∞ := by
    calc ∫⁻ ξ, ‖mild F t ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, (∫⁻ s, ‖F s ξ‖ₑ ^ 2 ∂μt) * ENNReal.ofReal t := lintegral_mono hsq
      _ = (∫⁻ s, (∫⁻ ξ, ‖F s ξ‖ₑ ^ 2) ∂μt) * ENNReal.ofReal t := by
          rw [lintegral_mul_const' _ _ ofReal_ne_top, hswap]
      _ = (∫⁻ s in Ioc 0 t, eLpNorm (F s) 2 volume ^ 2) * ENNReal.ofReal t := by
          congr 1
          refine lintegral_congr fun s => ?_
          rw [sq_eLpNorm_two]
      _ ≤ (∫⁻ s in Ici 0, eLpNorm (F s) 2 volume ^ 2) * ENNReal.ofReal t := by
          gcongr
          exact fun x (hx : x ∈ Ioc 0 t) => le_of_lt hx.1
      _ < ∞ := ENNReal.mul_lt_top hfin ofReal_lt_top
  have hmem : MemLp (mild F t) 2 volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ofNat_ne_top]
    simpa only [toReal_ofNat, ENNReal.rpow_two] using hint
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, fun U hU => ?_⟩
  exact Lp.ext (hU.trans hmem.coeFn_toLp.symm)
