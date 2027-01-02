-- corrects: arxiv-2610.00275
import Mathlib

/-!
# Query balls of radius Δ/ε + δ always contain a Goldstein stationary point

Source: https://arxiv.org/abs/2610.00275 (Haihan Zhang, Wendao Wu, Chenheng Zhang, Yanyi Li,
Chunyuan Zheng, Cong Fang, Haoxuan Li, Zhouchen Lin, Joint Lower Bounds for Zeroth-Order
Nonconvex Optimization on Euclidean Balls, 2026)
Credit: @pankajarm

The site asks (1) for a matching minimax characterization of the stochastic zeroth-order query
complexity of finding a `(δ, ε)`-Goldstein stationary point on query balls of one common radius,
and (2) for the lower bound with the unrestricted global gap. The source's hard family lives on
a ball of radius `Θ(Δ/ε)` that is guaranteed to contain a stationary point. This edition proves,
for every differentiable `f : ℝ^d → ℝ` and with the Goldstein set and residual of the merged
statement (copied word for word):

1. Descent step: if `G_δ(f, x) > ε ≥ 0`, some `y` with `‖y - x‖ ≤ δ` has `f y ≤ f x - δ ε` (a step
   of length `δ` against the least-norm element of the Goldstein set).
2. Existence at radius `Δ/ε + δ`: if `δ, ε > 0`, `Δ ≥ 0` and `f x₀ - f x ≤ Δ` for all `x` with
   `‖x - x₀‖ ≤ Δ/ε + δ`, then some `x` with `‖x - x₀‖ ≤ Δ/ε` has `G_δ(f, x) ≤ ε`.

The merged statement's instance shows that below radius `Δ/ε` a gap bound on the ball gives no
such point (a linear `L₀`-Lipschitz objective with no stationary point). So the least radius at
which every query ball with gap `Δ` must contain a stationary point lies in `[Δ/ε, Δ/ε + δ]`.

This is a background result for item 1: it fixes the scale of a common radius but gives no query
complexity bound, upper or lower. Items 1 and 2 themselves are not covered. It is deterministic
and concerns differentiable objectives only (the source's hard family is smooth); the Clarke
version for nonsmooth `f` is not covered.

Earlier edition. The merged statement arxiv-2610.00275 on upstream main (by @ceejcake, upstream
pull request 113561) states the source's Lemma 6.4 and the linear instance behind its
Proposition 4.3; its merged proof is by @ceejcake (upstream pull request 114158, 29 November 2026).
The review of 13 December 2026 flagged it as settling no open question. This edition keeps its
two definitions word for word and does not restate its theorem.

Earlier work. The least-norm descent step is the classical argument of A. A. Goldstein
(Optimization of Lipschitz continuous functions, Math. Programming 13 (1977)), used again by
J. Zhang, H. Lin, S. Jegelka, S. Sra and A. Jadbabaie (ICML 2020) for Goldstein stationarity. I
found no Lean formalization of it in the upstream statements, chalu72's branches or the
PythonProgrammer77 research list (1 January 2027); GitHub code search was not run (rationed by
project rule).
-/

namespace OMA.S_arxiv_2610_00275_c2

/-- The Goldstein `δ`-subdifferential of a `C¹` function `f` at `x`: the closed convex hull of
the gradients `∇f(y)` over the points `y` with `‖y - x‖ ≤ δ`. -/
noncomputable def goldstein {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (convexHull ℝ (gradient f '' Metric.closedBall x δ))

/-- The Goldstein residual `G_δ(f, x) = dist(0, ∂_δ f(x))`. -/
noncomputable def goldsteinResidual {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist 0 (goldstein f δ x)

theorem main :
    (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ ε : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      Differentiable ℝ f → 0 < δ → 0 ≤ ε → ε < goldsteinResidual f δ x →
      ∃ y, ‖y - x‖ ≤ δ ∧ f y ≤ f x - δ * ε) ∧
    (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ ε Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      Differentiable ℝ f → 0 < δ → 0 < ε → 0 ≤ Δ →
      (∀ x ∈ Metric.closedBall x₀ (Δ / ε + δ), f x₀ - f x ≤ Δ) →
      ∃ x ∈ Metric.closedBall x₀ (Δ / ε), goldsteinResidual f δ x ≤ ε) := by sorry

end OMA.S_arxiv_2610_00275_c2
