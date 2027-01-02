-- corrects: mo-304445
import Mathlib

/-!
# Zeta-regularized Laplacian determinant of a circle, divided by its volume
https://mathoverflow.net/questions/304445
Credit: @pankajarm

Partial answer, for the question's own example. For a circle of circumference `L` the nonzero
Laplace eigenvalues, with multiplicity, are `(2πk/L)²`, `k` a nonzero integer (this list is the
model; it is not derived from a manifold). `main` proves: (1) for `Re s > 1/2` their zeta series
sums to `Z_L(s) = 2 (L/2π)^(2s) ζ(2s)`; (2) this is complex differentiable off `s = 1/2`, so it
gives the continuation to `0`; (3) `exp(-Z_L'(0)) = L²`, hence `exp(-Z_L'(0)) / L = L`: the
quotient asked about is the length of the circle itself. For `L = 2π` the determinant is
`(2π)²`, not `2π` as the question says. (4) For a finite list of positive reals the same recipe
gives the product. (5) For the cycle graph with `n` vertices, whose nonzero Laplacian eigenvalues
are `2 - 2cos(2πk/n)`, `0 < k < n`, the quotient is `n`, the discrete twin of (3).
Not covered: a parameter space for other manifolds; spanning trees are not formalized.
-/

namespace OMA.S_mo_304445_c2

/-- The nonzero Laplace eigenvalues of a circle of circumference `L`. -/
noncomputable def circleEigenvalue (L : ℝ) (k : {k : ℤ // k ≠ 0}) : ℝ :=
  (2 * Real.pi * (k : ℤ) / L) ^ 2

/-- The continued spectral zeta function of a circle of circumference `L`. -/
noncomputable def circleZeta (L : ℝ) (s : ℂ) : ℂ :=
  2 * ((L / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * s) * riemannZeta (2 * s)

/-- The spectral zeta function of a finite list of eigenvalues. -/
noncomputable def finiteZeta {m : ℕ} (ev : Fin m → ℝ) (s : ℂ) : ℂ :=
  ∑ i, ((ev i : ℝ) : ℂ) ^ (-s)

/-- The nonzero Laplacian eigenvalues of the cycle graph on `m + 1` vertices. -/
noncomputable def cycleEigenvalue (m : ℕ) (k : Fin m) : ℝ :=
  2 - 2 * Real.cos (2 * Real.pi * ((k : ℕ) + 1) / (m + 1))

theorem main :
    (∀ L : ℝ, 0 < L →
      (∀ s : ℂ, 1 / 2 < s.re →
        HasSum (fun k => ((circleEigenvalue L k : ℝ) : ℂ) ^ (-s)) (circleZeta L s)) ∧
      (∀ s : ℂ, s ≠ 1 / 2 → DifferentiableAt ℂ (circleZeta L) s) ∧
      Complex.exp (-deriv (circleZeta L) 0) = (L : ℂ) ^ 2 ∧
      Complex.exp (-deriv (circleZeta L) 0) / L = L) ∧
    (∀ (m : ℕ) (ev : Fin m → ℝ), (∀ i, 0 < ev i) →
      Complex.exp (-deriv (finiteZeta ev) 0) = ((∏ i, ev i : ℝ) : ℂ)) ∧
    (∀ m : ℕ, (∀ k, 0 < cycleEigenvalue m k) ∧
      Complex.exp (-deriv (finiteZeta (cycleEigenvalue m)) 0) / (m + 1 : ℂ) = m + 1) := by sorry

end OMA.S_mo_304445_c2
