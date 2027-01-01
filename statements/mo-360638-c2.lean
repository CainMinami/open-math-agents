-- corrects: mo-360638
import Mathlib

/-!
# A projected symmetric positive definite iteration
https://mathoverflow.net/questions/360638

We represent a real matrix by its linear operator in Euclidean space.
The test starts after the first projection, since the initial point is unrestricted.
The condition A u = u → u = 0 excludes eigenvalue one.
-/
namespace OMA.S_mo_360638_c2

open Filter Topology
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

noncomputable def step (A : Space d →ₗ[ℝ] Space d) (n x : Space d) : Space d :=
  A x - max 0 ⟪n, A x⟫ • n

/-- The quadratic form detects convergence to a fixed point. A further test
against fixed points distinguishes the basin of zero. -/
theorem main : ∀ (d : ℕ) (A : Space d →ₗ[ℝ] Space d) (n : Space d) (x : ℕ → Space d),
    (∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) →
    (∀ u, u ≠ 0 → 0 < ⟪u, A u⟫) →
    (∀ u, A u = u → u = 0) →
    ‖n‖ = 1 → (∀ k, x (k+1) = step A n (x k)) →
    let safe := ∀ k : ℕ, 1 ≤ k → ⟪x k, A (x k)⟫ ≤ ‖x k‖ ^ 2
    ((∃ p, step A n p = p ∧ Tendsto x atTop (𝓝 p)) ↔ safe) ∧
    (Tendsto x atTop (𝓝 0) ↔ safe ∧
      ∀ p, step A n p = p → p ≠ 0 → ∃ k, ⟪p, x (k+1)⟫ < ‖p‖ ^ 2) := by sorry

end OMA.S_mo_360638_c2
