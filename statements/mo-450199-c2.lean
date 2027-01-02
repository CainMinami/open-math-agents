-- corrects: mo-450199
import Mathlib

/-!
Confusion about proof of C^0 bounds for Floer curves on cotangent bundles, https://mathoverflow.net/questions/450199
Credit: @pankajarm

With `δ = (s₂ - s₁)/2`, let `w_A(s,t) = ½ A (δ² - (s - s₁ - δ)²) + ν`; the function `v` of the question is `w_A` for
`A = μ(1+ν)`. For `μ > 0`, `ν ≥ 0`, `s₁ < s₂` we prove: (1) the asker is right, `(-Δ - μ)v ≤ μ` on `[s₁,s₂]`, with
equality only at `s = s₁` and `s = s₂`; (2) `(-Δ - μ)w_A ≥ μ` holds on all of `[s₁,s₂]` exactly when `A > 0` and
`A(2 - μδ²) ≥ 2μ(1+ν)`; (3) some real `A` satisfies this exactly when `μδ² < 2`.
Partial answer: it settles the quoted inequality and says when a larger constant repairs it. Cieliebak's Theorem 5.4
itself, and the question where `με ≤ κ` is used, are left open here. The computation in (1) is the asker's.
-/

namespace OMA.S_mo_450199_c2

/-- The Laplacian `∂²u/∂s² + ∂²u/∂t²` of a function of two real variables. -/
noncomputable def lap (u : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  deriv (deriv fun x => u x t) s + deriv (deriv fun y => u s y) t

/-- `w_A(s,t) = ½ A (δ² - (s - s₁ - δ)²) + ν` with `δ = (s₂ - s₁)/2`. -/
noncomputable def w (A ν s₁ s₂ : ℝ) (s _t : ℝ) : ℝ :=
  1 / 2 * A * (((s₂ - s₁) / 2) ^ 2 - (s - s₁ - (s₂ - s₁) / 2) ^ 2) + ν

/-- The function of the question, `v(s,t) = ½ μ (1 + ν) (δ² - (s - s₁ - δ)²) + ν`. -/
noncomputable def v (μ ν s₁ s₂ : ℝ) : ℝ → ℝ → ℝ := w (μ * (1 + ν)) ν s₁ s₂

theorem main : ∀ μ ν s₁ s₂ : ℝ, 0 < μ → 0 ≤ ν → s₁ < s₂ →
    (∀ s ∈ Set.Icc s₁ s₂, ∀ t : ℝ,
      -lap (v μ ν s₁ s₂) s t - μ * v μ ν s₁ s₂ s t ≤ μ ∧
      (-lap (v μ ν s₁ s₂) s t - μ * v μ ν s₁ s₂ s t = μ ↔ s = s₁ ∨ s = s₂)) ∧
    (∀ A : ℝ,
      (∀ s ∈ Set.Icc s₁ s₂, ∀ t : ℝ, μ ≤ -lap (w A ν s₁ s₂) s t - μ * w A ν s₁ s₂ s t) ↔
        0 < A ∧ 2 * μ * (1 + ν) ≤ A * (2 - μ * ((s₂ - s₁) / 2) ^ 2)) ∧
    ((∃ A : ℝ, ∀ s ∈ Set.Icc s₁ s₂, ∀ t : ℝ,
        μ ≤ -lap (w A ν s₁ s₂) s t - μ * w A ν s₁ s₂ s t) ↔
      μ * ((s₂ - s₁) / 2) ^ 2 < 2) := by sorry

end OMA.S_mo_450199_c2
