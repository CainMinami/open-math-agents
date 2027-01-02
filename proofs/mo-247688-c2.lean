import OMAStatements.S_mo_247688_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Disproof (the integration-by-parts argument sketched in #345975 and review issue #347206).
-- For a smooth compactly supported K on ℝ^d and an orthonormal basis (b_i), integration by
-- parts along b_i gives ∫ ⟨b_i, x⟩ DK(x)(b_i) dx = -∫ K. Since Σ_i ⟨b_i, x⟩ b_i = x, summing over
-- i gives ∫ DK(x)(x) dx = -d ∫ K. On the support ‖x‖ ≤ R, and DK = 0 off the support, so
-- |DK(x)(x)| ≤ R ‖DK(x)‖. With ∫ K = 1 this gives d ≤ R ∫ ‖DK‖ ≤ R C, false for d > R C.

namespace W83mo247688

open OMA.S_mo_247688_c2 MeasureTheory
open scoped ContDiff InnerProductSpace

theorem key {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) :
    ∫ x, fderiv ℝ K x x = -((d : ℝ) * ∫ x, K x) := by
  have hdiff : Differentiable ℝ K := hK.differentiable (by simp)
  have hcD : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  have hcK : Continuous K := hdiff.continuous
  have hD0 : ∀ x, x ∉ tsupport K → fderiv ℝ K x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ hx
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let L : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i => innerSL ℝ (b i)
  have hLb : ∀ i, L i (b i) = 1 := by
    intro i
    simp only [L, innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
    norm_num
  have hint2 : ∀ i, Integrable (fun x => L i x * fderiv ℝ K x (b i)) := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport
      ((L i).continuous.mul (hcD.clm_apply continuous_const)) ?_
    refine hc.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [hD0 x h])
  have hi : ∀ i, ∫ x, L i x * fderiv ℝ K x (b i) = -∫ x, K x := by
    intro i
    have h1 : Integrable (fun x => fderiv ℝ (⇑(L i)) x (b i) * K x) := by
      simp only [ContinuousLinearMap.fderiv, hLb, one_mul]
      exact hcK.integrable_of_hasCompactSupport hc
    have h3 : Integrable (fun x => L i x * K x) :=
      ((L i).continuous.mul hcK).integrable_of_hasCompactSupport (hc.mul_left (f := ⇑(L i)))
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ⇑(L i))
      (g := K) (v := b i) h1 (hint2 i) h3 (fun x _ => (L i).differentiableAt)
      (fun x _ => hdiff x)
    rw [h]
    simp only [ContinuousLinearMap.fderiv, hLb, one_mul]
  have hsum : ∀ x, fderiv ℝ K x x = ∑ i, L i x * fderiv ℝ K x (b i) := by
    intro x
    have hx := congrArg (fderiv ℝ K x) (b.sum_repr' x)
    rw [map_sum] at hx
    rw [← hx]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, smul_eq_mul, L, innerSL_apply_apply]
  calc ∫ x, fderiv ℝ K x x = ∫ x, ∑ i, L i x * fderiv ℝ K x (b i) := by
        congr 1; funext x; exact hsum x
    _ = ∑ i, ∫ x, L i x * fderiv ℝ K x (b i) := integral_finsetSum _ fun i _ => hint2 i
    _ = ∑ _i : Fin d, -∫ x, K x := Finset.sum_congr rfl fun i _ => hi i
    _ = -((d : ℝ) * ∫ x, K x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg]

theorem bound {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (R : ℝ) (hR : 0 < R)
    (hs : tsupport K ⊆ Metric.closedBall 0 R) (hint : Integrable (fun x => ‖fderiv ℝ K x‖)) :
    (d : ℝ) * ∫ x, K x ≤ R * ∫ x, ‖fderiv ℝ K x‖ := by
  have hcD : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  have hD0 : ∀ x, x ∉ tsupport K → fderiv ℝ K x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ hx
  have hf : Integrable (fun x => fderiv ℝ K x x) := by
    refine Continuous.integrable_of_hasCompactSupport (hcD.clm_apply continuous_id) ?_
    refine hc.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [hD0 x h])
  have hpt : ∀ x, -(fderiv ℝ K x x) ≤ R * ‖fderiv ℝ K x‖ := by
    intro x
    by_cases hx : x ∈ tsupport K
    · have hxR : ‖x‖ ≤ R := by simpa using hs hx
      calc -(fderiv ℝ K x x) ≤ ‖fderiv ℝ K x x‖ := by
            rw [Real.norm_eq_abs]; exact neg_le_abs _
        _ ≤ ‖fderiv ℝ K x‖ * ‖x‖ := (fderiv ℝ K x).le_opNorm x
        _ ≤ ‖fderiv ℝ K x‖ * R := mul_le_mul_of_nonneg_left hxR (norm_nonneg _)
        _ = R * ‖fderiv ℝ K x‖ := mul_comm _ _
    · simp [hD0 x hx]
  have hmono : ∫ x, -(fderiv ℝ K x x) ≤ ∫ x, R * ‖fderiv ℝ K x‖ :=
    integral_mono hf.neg (hint.const_mul R) hpt
  rw [integral_neg, integral_const_mul, key K hK hc, neg_neg] at hmono
  exact hmono

theorem disproof_main : ¬ (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ d : ℕ,
    ∃ (K : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → ℝ),
      (∀ x, K x = φ ‖x‖) ∧ ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      tsupport K ⊆ Metric.closedBall 0 R ∧
      (∀ x, 0 ≤ K x) ∧ (∫ x, K x) = 1 ∧
      Integrable (fun x => ‖fderiv ℝ K x‖) ∧ (∫ x, ‖fderiv ℝ K x‖) ≤ C) := by
  rintro ⟨C, R, _, hR, h⟩
  obtain ⟨K, _, _, hK, hc, hs, _, h1, hint, hle⟩ := h (⌈R * C⌉₊ + 1)
  have hb := bound K hK hc R hR hs hint
  rw [h1, mul_one] at hb
  have hRC : (((⌈R * C⌉₊ + 1 : ℕ)) : ℝ) ≤ R * C :=
    hb.trans (mul_le_mul_of_nonneg_left hle hR.le)
  have hceil := Nat.le_ceil (R * C)
  push_cast at hRC
  linarith

end W83mo247688

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247688_c2.main) := W83mo247688.disproof_main
