-- corrects: arxiv-2003.01415
import Mathlib

/-!
# Exact quadratic optimal transport between uniform point clouds on the line

Source: https://arxiv.org/abs/2003.01415
Credit: @pankajarm; the problem of computing OT distances is the motivation of Arthur Mensch and
Gabriel Peyré (Online Sinkhorn); the monotone-matching fact is classical.

For sorted points `x₁ ≤ … ≤ xₙ` and `y₁ ≤ … ≤ yₙ`, the couplings of the two uniform measures
are `P / n` with `P` doubly stochastic, and the quadratic transport cost of `P` is
`Σᵢⱼ Pᵢⱼ (xᵢ - yⱼ)²`. This is a partial answer: it proves the least cost over all couplings is
`Σᵢ (xᵢ - yᵢ)²`, attained by the monotone matching, so `n · W₂²` is computed exactly for uniform
point clouds on ℝ. Non-discrete measures, higher dimensions and entropic regularization are
not covered.
-/

namespace OMA.S_arxiv_2003_01415_c2

/-- Doubly stochastic `n × n` matrices: `n` times the couplings of two uniform measures. -/
def IsDS {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

/-- Quadratic transport cost of the coupling `P`. -/
def cost {n : ℕ} (x y : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * (x i - y j) ^ 2

theorem main : ∀ (n : ℕ) (x y : Fin n → ℝ), Monotone x → Monotone y →
    IsLeast {c | ∃ P : Fin n → Fin n → ℝ, IsDS P ∧ c = cost x y P} (∑ i, (x i - y i) ^ 2) := by
  sorry

end OMA.S_arxiv_2003_01415_c2
