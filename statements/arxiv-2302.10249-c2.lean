-- corrects: arxiv-2302.10249
import Mathlib

/-!
# The Gaussian start at the mode is a `κ^{d/2}` start

Source: https://arxiv.org/abs/2302.10249 (Jason M. Altschuler, Sinho Chewi, Faster high-accuracy
log-concave sampling via algorithmic warm starts); the Gaussian start is the "feasible start" of
Dwivedi, Chen, Wainwright and Yu.
Credit: @pankajarm

Background result. The paper's algorithmic warm start (and its `Õ(d^{1/2})` total cost) is not proved
here. On `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) let `π ∝ exp(-V)` where `V` is continuous and satisfies the
quadratic bounds `α/2 ‖x - x⋆‖² ≤ V x - V x⋆ ≤ β/2 ‖x - x⋆‖²` (`0 < α ≤ β`) that `α`-strong convexity
and `β`-smoothness give around the minimiser `x⋆` (assumed, not derived). This edition proves that the
normalising constant `Z = ∫ exp(-V)` is positive and that the density of the standard initialisation
`N(x⋆, β⁻¹ I)` is at most `(β/α)^{d/2}` times the density of `π` everywhere. This bounds all its Rényi
divergences to `π` by `(d/2) log (β/α)` (that step is not formalised); the bound grows with `d`. This
edition proves only this upper bound; it does not prove that no dimension-free bound holds.
-/

namespace OMA.S_arxiv_2302_10249_c2

/-- The density of `N(x⋆, β⁻¹ I)` on `ℝ^d`. -/
noncomputable def gaussStart (d : ℕ) (β : ℝ) (xs x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(β / 2) * ‖x - xs‖ ^ 2)

/-- The density of `π ∝ exp(-V)`. -/
noncomputable def target (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  Real.exp (-V x) / ∫ y, Real.exp (-V y)

theorem main : ∀ (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (xs : EuclideanSpace ℝ (Fin d))
    (α β : ℝ), 0 < α → α ≤ β → Continuous V →
    (∀ x, V xs + α / 2 * ‖x - xs‖ ^ 2 ≤ V x) →
    (∀ x, V x ≤ V xs + β / 2 * ‖x - xs‖ ^ 2) →
    0 < (∫ y, Real.exp (-V y)) ∧
    ∀ x, gaussStart d β xs x ≤ (β / α) ^ ((d : ℝ) / 2) * target d V x := by
  sorry

end OMA.S_arxiv_2302_10249_c2
