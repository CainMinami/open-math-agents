-- corrects: arxiv-2005.11661
import Mathlib

/-!
# Steady shear flows and slowly decaying layers for 2D Navier-Stokes with vertical dissipation

Source: https://arxiv.org/abs/2005.11661
Credit: @pankajarm; the question is posed by Oussama Ben Said, Uddhaba Raj Pandey and Jiahong Wu.

The open question is the stability of the 2D Navier-Stokes equations
`u_t + u·∇u + ∇p = ν ∂_yy u`, `div u = 0` (only vertical dissipation, no temperature).
This is a partial answer showing why zero is not asymptotically stable with a uniform rate:
every vertical shear `u = (0, f(x))`, `p = 0` is an exact steady solution (so it never decays), and
`u = (exp(-ν k² t) sin(k y), 0)`, `p = 0` is an exact solution decaying at the arbitrarily slow
rate `ν k²`. Derivatives are written with `deriv` along each coordinate. Lyapunov stability in
Sobolev norms, which is the actual open question, is not covered.
-/

namespace OMA.S_arxiv_2005_11661_c2

/-- `(u₁, u₂, p)`, functions of `(t, x, y)`, solve 2D Navier-Stokes with only vertical
dissipation `ν ∂_yy`, pointwise, with derivatives taken by `deriv` in one variable at a time. -/
def IsSol (ν : ℝ) (u₁ u₂ p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x y : ℝ,
    deriv (fun s => u₁ s x y) t + u₁ t x y * deriv (fun s => u₁ t s y) x +
        u₂ t x y * deriv (fun s => u₁ t x s) y + deriv (fun s => p t s y) x =
      ν * deriv (fun s => deriv (fun r => u₁ t x r) s) y ∧
    deriv (fun s => u₂ s x y) t + u₁ t x y * deriv (fun s => u₂ t s y) x +
        u₂ t x y * deriv (fun s => u₂ t x s) y + deriv (fun s => p t x s) y =
      ν * deriv (fun s => deriv (fun r => u₂ t x r) s) y ∧
    deriv (fun s => u₁ t s y) x + deriv (fun s => u₂ t x s) y = 0

theorem main : ∀ ν : ℝ,
    (∀ f : ℝ → ℝ, IsSol ν (fun _ _ _ => 0) (fun _ x _ => f x) (fun _ _ _ => 0)) ∧
    (∀ k : ℝ, IsSol ν (fun t _ y => Real.exp (-(ν * k ^ 2) * t) * Real.sin (k * y))
      (fun _ _ _ => 0) (fun _ _ _ => 0)) := by
  sorry

end OMA.S_arxiv_2005_11661_c2
