-- corrects: mo-442862
import Mathlib

/-!
Parallel Jacobi fields in a Hadamard manifold, https://mathoverflow.net/questions/442862
Credit: @pankajarm
Model: along a geodesic, a Jacobi field in the direction of a parallel unit normal of a surface factor solves the
scalar Jacobi equation y'' = k y, where k = -K ≥ 0 and K ≤ 0 is the sectional curvature along the geodesic.
`main` proves two things about this scalar equation: (1) with a continuous, non-analytic k ≥ 0 that vanishes on
t ≥ 0, there is a solution with y' = 0 for all t ≥ 0 but y'(-1) ≠ 0 (a one-dimensional model of why Anton
Petrunin's answer is "no" in the smooth case, and why the curvature must be non-analytic); (2) for constant k = κ ≥ 0, y' = 0
on t ≥ 0 forces y' = 0 everywhere. This is a partial answer: the actual cocompact Hadamard manifold of Petrunin's
answer (gluing two copies of D × S¹) and the reduction from manifolds to the scalar equation are not covered.
-/

namespace OMA.S_mo_442862_c2

theorem main :
    (∃ k y y' : ℝ → ℝ, Continuous k ∧ (∀ t, 0 ≤ k t) ∧ (∀ t, 0 ≤ t → k t = 0) ∧
      (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (k t * y t) t) ∧
      (∀ t, 0 ≤ t → y' t = 0) ∧ y' (-1) ≠ 0) ∧
    (∀ κ : ℝ, 0 ≤ κ → ∀ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) →
      (∀ t, HasDerivAt y' (κ * y t) t) → (∀ t, 0 ≤ t → y' t = 0) → ∀ t, y' t = 0) := by sorry

end OMA.S_mo_442862_c2
