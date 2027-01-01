import OMAStatements.S_arxiv_2302_12229_c2
import Mathlib

/-
Route: for `ρ = N(μ, 1)` and `π = N(0, 1)`, `log(ρ/π)(x) = μ x - μ²/2`, so `KL(ρ‖π) = μ²/2`
(mean of `N(μ,1)` is `μ`), `∂_x log(ρ/π) = μ` and `∂_x ρ = -(x - μ) ρ`. A moving mean `μ(s)` gives
`∂_s ρ = ρ (x - μ) μ'`; with `μ' = -μ` (FR) or `μ' = -2μ` (WFR) both sides agree.
-/

namespace K2_arxiv_2302_12229

open OMA.S_arxiv_2302_12229_c2 ProbabilityTheory MeasureTheory

lemma g_eq (μ x : ℝ) : gauss μ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by
  simp [gauss, gaussianPDFReal_def]

lemma log_ratio (μ x : ℝ) : Real.log (gauss μ x / gauss 0 x) = μ * x - μ ^ 2 / 2 := by
  rw [g_eq, g_eq]
  have hA : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hA, ← Real.exp_sub, Real.log_exp]
  ring

lemma kl_eq (μ : ℝ) : kl (gauss μ) (gauss 0) = μ ^ 2 / 2 := by
  unfold kl
  simp_rw [log_ratio]
  have h1 : ∫ x, gauss μ x * (μ * x - μ ^ 2 / 2) =
      ∫ x, (μ * x - μ ^ 2 / 2) ∂(gaussianReal μ 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  have hint : Integrable (fun x : ℝ => x) (gaussianReal μ 1) :=
    (memLp_id_gaussianReal (μ := μ) (v := 1) 1).integrable le_rfl
  rw [h1, integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp
  ring

lemma time_deriv (μ : ℝ → ℝ) (μ' t x : ℝ) (hμ : HasDerivAt μ μ' t) :
    HasDerivAt (fun s => gauss (μ s) x) (gauss (μ t) x * ((x - μ t) * μ')) t := by
  have hf : (fun s => gauss (μ s) x) =
      fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ s) ^ 2 / 2) := by
    funext s; exact g_eq _ _
  rw [hf]
  have he : HasDerivAt (fun s => -(x - μ s) ^ 2 / 2) ((x - μ t) * μ') t :=
    (((hμ.const_sub x).pow 2).neg.div_const 2).congr_deriv (by push_cast; ring)
  have h := he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr_deriv ?_
  rw [g_eq]
  ring

lemma space_deriv (μ x : ℝ) :
    HasDerivAt (fun y => gauss μ y) (gauss μ x * (-(x - μ))) x := by
  have hf : (fun y => gauss μ y) =
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - μ) ^ 2 / 2) := by
    funext y; exact g_eq _ _
  rw [hf]
  have he : HasDerivAt (fun y => -(y - μ) ^ 2 / 2) (-(x - μ)) x :=
    ((((hasDerivAt_id' x).sub_const μ).pow 2).neg.div_const 2).congr_deriv (by push_cast; ring)
  have h := he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr_deriv ?_
  rw [g_eq]
  ring

lemma flux (μ x : ℝ) :
    deriv (fun y => gauss μ y * deriv (fun z => Real.log (gauss μ z / gauss 0 z)) y) x =
      gauss μ x * (-(x - μ)) * μ := by
  have hd : ∀ y, deriv (fun z => Real.log (gauss μ z / gauss 0 z)) y = μ := by
    intro y
    have : (fun z => Real.log (gauss μ z / gauss 0 z)) = fun z => μ * z - μ ^ 2 / 2 := by
      funext z; exact log_ratio μ z
    rw [this]
    have h := ((hasDerivAt_id' y).const_mul μ).sub_const (μ ^ 2 / 2)
    rw [h.deriv, mul_one]
  simp_rw [hd]
  exact ((space_deriv μ x).mul_const μ).deriv

end K2_arxiv_2302_12229

open OMA.S_arxiv_2302_12229_c2 K2_arxiv_2302_12229 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229_c2.main := by
  intro m t x
  have hfr : HasDerivAt (fun s => m * Real.exp (-s)) (m * (Real.exp (-t) * (-1))) t :=
    ((hasDerivAt_neg t).exp).const_mul m
  have hwfr : HasDerivAt (fun s => m * Real.exp (-(2 * s)))
      (m * (Real.exp (-(2 * t)) * (-(2 * 1)))) t :=
    (((hasDerivAt_id t).const_mul 2).neg.exp).const_mul m
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · unfold frFlow
    convert time_deriv (fun s => m * Real.exp (-s)) _ t x hfr using 1
    rw [log_ratio, kl_eq]
    ring
  · unfold wfrFlow
    convert time_deriv (fun s => m * Real.exp (-(2 * s))) _ t x hwfr using 1
    rw [flux, log_ratio, kl_eq]
    ring
  · simp [frFlow]
  · simp [wfrFlow]
  · unfold frFlow
    rw [kl_eq, mul_pow, sq (Real.exp (-t)), ← Real.exp_add]
    ring_nf
