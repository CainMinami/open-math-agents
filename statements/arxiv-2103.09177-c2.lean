-- corrects: arxiv-2103.09177
import Mathlib

/-!
# Implicit regularization of gradient descent in overparametrized least squares

Source: https://arxiv.org/abs/2103.09177
Credit: @pankajarm; Peter L. Bartlett, Andrea Montanari and Alexander Rakhlin, whose survey explains
that gradient methods on overparametrized models find interpolating solutions with implicit
regularization, the linear least squares case being the basic example.

This is a partial answer for linear regression with data matrix `X` (`n × d`) and labels `y`.
Gradient descent on `‖X θ - y‖² / 2` from `θ₀ = 0` with any step size `η` keeps every iterate in the
row space `range Xᵀ`; an interpolant `X θ = y` in that row space has the least Euclidean norm among
all interpolants and is the unique one of that norm; so any limit of gradient descent that
interpolates is the minimum-norm interpolant. Convergence itself, and benign overfitting
(risk bounds), are not covered.
-/

namespace OMA.S_arxiv_2103_09177_c2

open Matrix Filter Topology

/-- Gradient descent on the least squares loss `‖X θ - y‖² / 2`, started at `0`, step size `η`. -/
def gd {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (η : ℝ) : ℕ → (Fin d → ℝ)
  | 0 => 0
  | t + 1 => gd X y η t - η • (Xᵀ *ᵥ (X *ᵥ gd X y η t - y))

theorem main : ∀ (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (η : ℝ),
    (∀ t, ∃ u : Fin n → ℝ, gd X y η t = Xᵀ *ᵥ u) ∧
    (∀ (u : Fin n → ℝ) (θ : Fin d → ℝ), X *ᵥ (Xᵀ *ᵥ u) = y → X *ᵥ θ = y →
      (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) ≤ θ ⬝ᵥ θ ∧
      ((Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) = θ ⬝ᵥ θ → θ = Xᵀ *ᵥ u)) ∧
    (∀ θinf : Fin d → ℝ, Tendsto (gd X y η) atTop (𝓝 θinf) → X *ᵥ θinf = y →
      ∀ θ : Fin d → ℝ, X *ᵥ θ = y → θinf ⬝ᵥ θinf ≤ θ ⬝ᵥ θ) := by sorry

end OMA.S_arxiv_2103_09177_c2
