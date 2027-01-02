import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hecke (1936) Inverse Mellin Transform Reduction for Non-Totally-Real BSD `L`-Functions (`...R1.H2.R1`)

Reduces `OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1.H2`
(existence of a rapid-decay Mellin kernel `f` on `(0, ∞)` realizing `Γ(s)^d * c^s * E.LSeries s`
for elliptic curves `E` over non-totally-real number fields `K` of degree `d > 2`) to:
- `H1`: Hasse-Weil entire analytic continuation of `Λ(s) = Γ(s)^d * c^s * E.LSeries s` with
  uniform quadratic vertical-strip decay `‖Λ s‖ ≤ C / (1 + s.im ^ 2)` on every strip `a ≤ s.re ≤ b`.
- `H2`: Cauchy vertical contour-shift independence for the inverse Mellin transform `mellinInv σ Λ t`
  of any entire function `Λ` with uniform quadratic vertical-strip decay.

Inline inside `theorem main`, we construct `f := mellinInv 0 Λ` and prove unconditionally from
`H1` and `H2` that `f` is continuous (hence locally integrable) on `(0, ∞)`, satisfies
`f = O(t^(-M))` as `t → ∞` and `f = O(t^M)` as `t → 0+` for every `M : ℝ`, and satisfies
`mellin f s = Λ s` for all `s : ℂ` (in particular `3 / 2 < s.re`) via Fourier inversion.
-/

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H2_R1

open Real Complex Set MeasureTheory Filter
open scoped Topology FourierTransform

private lemma norm_ofReal_cpow_neg_vertical {t : ℝ} (ht : 0 < t) (σ y : ℝ) :
    ‖(t : ℂ) ^ (-(σ + y * I))‖ = t ^ (-σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  congr 1
  simp

private lemma vertical_integrable_of_quad_decay (Λ : ℂ → ℂ) (hdiff : Differentiable ℂ Λ)
    (hdecay : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C / (1 + s.im ^ 2)) (σ : ℝ) :
    Integrable (fun y : ℝ => Λ (σ + y * I)) := by
  obtain ⟨C, hC⟩ := hdecay σ σ
  have hcont : Continuous (fun y : ℝ => Λ (σ + y * I)) :=
    hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  refine (integrable_inv_one_add_sq.const_mul (max C 0)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have h1 := hC (σ + y * I) (by simp) (by simp)
  have hpos : 0 < 1 + y ^ 2 := by positivity
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at h1
  calc ‖Λ (σ + y * I)‖ ≤ C / (1 + y ^ 2) := h1
    _ ≤ max C 0 / (1 + y ^ 2) := div_le_div_of_nonneg_right (le_max_left C 0) hpos.le
    _ = max C 0 * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _

private lemma norm_mellinInv_le (Λ : ℂ → ℂ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖mellinInv σ Λ t‖ ≤ ((1 / (2 * π)) * ∫ y : ℝ, ‖Λ (σ + y * I)‖) * t ^ (-σ) := by
  rw [mellinInv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  have hnorm_le : ‖∫ y : ℝ, (t : ℂ) ^ (-(σ + y * I)) • Λ (σ + y * I)‖ ≤
      t ^ (-σ) * ∫ y : ℝ, ‖Λ (σ + y * I)‖ := by
    calc ‖∫ y : ℝ, (t : ℂ) ^ (-(σ + y * I)) • Λ (σ + y * I)‖
        ≤ ∫ y : ℝ, ‖(t : ℂ) ^ (-(σ + y * I)) • Λ (σ + y * I)‖ := norm_integral_le_integral_norm _
      _ = ∫ y : ℝ, t ^ (-σ) * ‖Λ (σ + y * I)‖ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [norm_smul, norm_ofReal_cpow_neg_vertical ht σ y]
      _ = t ^ (-σ) * ∫ y : ℝ, ‖Λ (σ + y * I)‖ := integral_const_mul _ _
  calc (1 / (2 * π)) * ‖∫ y : ℝ, (t : ℂ) ^ (-(σ + y * I)) • Λ (σ + y * I)‖
      ≤ (1 / (2 * π)) * (t ^ (-σ) * ∫ y : ℝ, ‖Λ (σ + y * I)‖) := by
        gcongr
    _ = ((1 / (2 * π)) * ∫ y : ℝ, ‖Λ (σ + y * I)‖) * t ^ (-σ) := by ring

private lemma continuousOn_mellinInv_zero (Λ : ℂ → ℂ) (hdiff : Differentiable ℂ Λ)
    (hdecay : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C / (1 + s.im ^ 2)) :
    ContinuousOn (mellinInv 0 Λ) (Set.Ioi 0) := by
  have hint : Integrable (fun y : ℝ => ‖Λ (0 + y * I)‖) :=
    (vertical_integrable_of_quad_decay Λ hdiff hdecay 0).norm
  have hcont_int : ContinuousOn (fun t : ℝ => ∫ y : ℝ, (t : ℂ) ^ (-((0 : ℝ) + y * I)) • Λ ((0 : ℝ) + y * I)) (Set.Ioi 0) := by
    refine continuousOn_of_dominated (bound := fun y : ℝ => ‖Λ ((0 : ℝ) + y * I)‖) ?_ ?_ hint ?_
    · intro t ht
      have ht' : (0 : ℝ) < t := ht
      have h1 : Continuous (fun y : ℝ => (t : ℂ) ^ (-((0 : ℝ) + y * I))) := by
        have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
        have hce : (fun y : ℝ => (t : ℂ) ^ (-((0 : ℝ) + y * I))) =
            fun y : ℝ => Complex.exp (Complex.log (t : ℂ) * (-((0 : ℝ) + y * I))) := by
          ext y; exact Complex.cpow_def_of_ne_zero htne _
        rw [hce]
        exact Complex.continuous_exp.comp
          (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg))
      have h2 : Continuous (fun y : ℝ => Λ ((0 : ℝ) + y * I)) :=
        hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      exact (h1.smul h2).aestronglyMeasurable
    · intro t ht
      filter_upwards with y
      rw [norm_smul, norm_ofReal_cpow_neg_vertical ht 0 y]
      simp
    · filter_upwards with y
      have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-((0 : ℝ) + y * I))) (Set.Ioi 0) := by
        have hcont_exp : ContinuousOn
            (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (-((0 : ℝ) + y * I)))) (Set.Ioi 0) := by
          refine Complex.continuous_exp.comp_continuousOn ?_
          refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
          exact Real.continuousOn_log.mono fun t ht => ne_of_gt ht
        refine hcont_exp.congr fun t ht => ?_
        have ht' : (0 : ℝ) < t := ht
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht'.ne'),
          ← Complex.ofReal_log ht'.le]
      exact h1.smul continuousOn_const
  unfold mellinInv
  exact continuousOn_const.smul hcont_int

private lemma hecke_mellin_inversion (Λ : ℂ → ℂ) (hdiff : Differentiable ℂ Λ)
    (hdecay : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C / (1 + s.im ^ 2))
    (hshift : ∀ σ₁ σ₂ t : ℝ, 0 < t → mellinInv σ₁ Λ t = mellinInv σ₂ Λ t) :
    ∃ f : ℝ → ℂ,
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M))) ∧
      (∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M)) ∧
      ∀ s : ℂ, 3 / 2 < s.re → mellin f s = Λ s := by
  let f : ℝ → ℂ := mellinInv 0 Λ
  have hloc : LocallyIntegrableOn f (Set.Ioi 0) :=
    (continuousOn_mellinInv_zero Λ hdiff hdecay).locallyIntegrableOn isOpen_Ioi.measurableSet
  have htop : ∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M)) := by
    intro M
    refine Asymptotics.IsBigO.of_bound ((1 / (2 * π)) * ∫ y : ℝ, ‖Λ (M + y * I)‖) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    change ‖mellinInv 0 Λ t‖ ≤ _
    rw [hshift 0 M t ht]
    exact norm_mellinInv_le Λ M ht
  have hbot : ∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M) := by
    intro M
    refine Asymptotics.IsBigO.of_bound ((1 / (2 * π)) * ∫ y : ℝ, ‖Λ (-M + y * I)‖) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht' _)]
    change ‖mellinInv 0 Λ t‖ ≤ _
    rw [hshift 0 (-M) t ht']
    simpa only [neg_neg, Complex.ofReal_neg] using norm_mellinInv_le Λ (-M) ht'
  refine ⟨f, hloc, htop, hbot, fun s _ => ?_⟩
  let σ : ℝ := s.re
  let h : ℝ → ℂ := fun y => Λ (σ + 2 * π * y * I)
  have h_cont : Continuous h :=
    hdiff.continuous.comp
      (continuous_const.add (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
  have h_int : Integrable h := by
    have h1 := vertical_integrable_of_quad_decay Λ hdiff hdecay σ
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    have h2 := h1.comp_mul_left' h2π
    refine h2.congr (ae_of_all _ fun y => ?_)
    dsimp only [Function.comp_apply, h]
    push_cast
    ring_nf
  have h_fInv_eq : ∀ u : ℝ, Real.exp (-σ * u) • f (Real.exp (-u)) = 𝓕⁻ h u := by
    intro u
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    change Real.exp (-σ * u) • mellinInv 0 Λ (Real.exp (-u)) = 𝓕⁻ h u
    rw [hshift 0 σ (Real.exp (-u)) hexp_pos, mellinInv_eq_fourierInv σ Λ hexp_pos]
    rw [Real.log_exp, neg_neg]
    change (Real.exp (-σ * u) : ℂ) • ((Real.exp (-u) : ℂ) ^ (-σ : ℂ) • 𝓕⁻ h u) = 𝓕⁻ h u
    have hprod : (Real.exp (-σ * u) : ℂ) * (Real.exp (-u) : ℂ) ^ (-σ : ℂ) = 1 := by
      rw [show (-σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Real.exp_pos (-u)).le,
        Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp,
        ← Complex.ofReal_mul, ← Real.exp_add]
      have hex : -σ * u + -u * -σ = 0 := by ring
      rw [hex, Real.exp_zero, Complex.ofReal_one]
    simp only [smul_eq_mul, ← mul_assoc, hprod, one_mul]
  have hmc : MellinConvergent f (σ : ℂ) := by
    have hbot' : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ (-(σ - 1))) := by
      simpa only [neg_sub] using hbot (1 - σ)
    exact mellinConvergent_of_isBigO_rpow hloc (htop (σ + 1)) (by simp) hbot' (by simp)
  have h_fInv_int : Integrable (𝓕⁻ h) := by
    have hg : Integrable (fun u : ℝ => Real.exp (-σ * u) • f (Real.exp (-u))) := by
      have hrexp_deriv : ∀ x ∈ Set.univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) Set.univ x :=
        fun x _ => mul_neg_one (Real.exp (-x)) ▸
          ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
      have hrexp_img : Real.exp ∘ Neg.neg '' Set.univ = Set.Ioi 0 := by
        rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]
      have hrexp_inj : Set.univ.InjOn (Real.exp ∘ Neg.neg) :=
        Real.exp_injective.injOn.comp neg_injective.injOn (Set.univ.mapsTo_univ _)
      rw [MellinConvergent, ← hrexp_img,
        integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hrexp_deriv hrexp_inj] at hmc
      have hmc' : Integrable (fun u : ℝ => Real.exp (-σ * u) • f (Real.exp (-u))) := by
        refine (integrableOn_univ.mp hmc).congr (ae_of_all _ fun u => ?_)
        dsimp only [Function.comp_apply]
        rw [abs_neg, abs_of_pos (Real.exp_pos (-u))]
        change (Real.exp (-u) : ℂ) • ((Real.exp (-u) : ℂ) ^ ((σ : ℂ) - 1) • f (Real.exp (-u))) =
          (Real.exp (-σ * u) : ℂ) • f (Real.exp (-u))
        simp only [smul_eq_mul, ← mul_assoc]
        congr 1
        rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (Real.exp_pos (-u)).le,
          Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp,
          ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      exact hmc'
    exact hg.congr (ae_of_all _ h_fInv_eq)
  have h_f_int : Integrable (𝓕 h) := by
    have hneg : Integrable (fun u : ℝ => 𝓕⁻ h (-u)) := h_fInv_int.comp_neg
    refine hneg.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [mellin_eq_fourier]
  have heq_fun : (fun u : ℝ => Real.exp (-s.re * u) • f (Real.exp (-u))) = 𝓕⁻ h :=
    funext h_fInv_eq
  rw [heq_fun, h_cont.fourier_fourierInv_eq h_int h_f_int]
  dsimp only [h, σ]
  have h2π : (2 * π : ℂ) ≠ 0 := by
    norm_cast
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero
  congr 1
  have hmul : (2 : ℂ) * ↑π * ↑(s.im / (2 * π)) = (s.im : ℂ) := by
    push_cast
    field_simp
  rw [hmul, Complex.re_add_im]

/-- Entire analytic continuation with vertical-strip quadratic decay for the completed elliptic
`L`-function over non-totally-real number fields of degree greater than 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → (∃ v : NumberField.InfinitePlace K, v.IsComplex) →
    ∃ (Λ : ℂ → ℂ) (c : ℝ), 0 < c ∧
      Differentiable ℂ Λ ∧
      (∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖Λ s‖ ≤ C / (1 + s.im ^ 2)) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = Complex.Gamma s ^ Module.finrank ℚ K * (c : ℂ) ^ s * E.LSeries s

/-- Cauchy vertical contour-shift independence for the inverse Mellin transform of any entire
function with uniform quadratic vertical-strip decay. -/
def H2 : Prop :=
  ∀ Λ : ℂ → ℂ, Differentiable ℂ Λ →
    (∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C / (1 + s.im ^ 2)) →
    ∀ σ₁ σ₂ t : ℝ, 0 < t → mellinInv σ₁ Λ t = mellinInv σ₂ Λ t

theorem main :
    H1 → H2 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ E _ hdeg hcpx
  obtain ⟨Λ, c, hc, hdiff, hdecay, heq⟩ := h1 K E hdeg hcpx
  obtain ⟨f, hloc, htop, hbot, hmellin⟩ := hecke_mellin_inversion Λ hdiff hdecay (h2 Λ hdiff hdecay)
  exact ⟨f, c, hc, hloc, htop, hbot, fun s hs => (hmellin s hs).trans (heq s hs)⟩

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H2_R1
