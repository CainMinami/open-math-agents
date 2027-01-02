-- corrects: mo-483989
import Mathlib

/-!
Convergence of finite-difference method for Cauchy-Riemann equations, https://mathoverflow.net/questions/483989
Credit: @pankajarm
Partial answer for the explicit scheme u ↦ u + (i / (2 r)) (u(j+1) - u(j-1)) with mesh ratio r > 0 (forward
step in y, centered difference in x). It is not stable: the bounded mode (-i)^j is multiplied by 1 + 1/r at each
step, so no bound uniform in the number of steps holds. So the stability hypothesis of the Lax equivalence theorem
fails for this scheme in the sup norm, and convergence cannot be obtained that way. The scheme is exact for affine
data f(t) = α t + β. Convergence for general real-analytic data is not covered.
-/

namespace OMA.S_mo_483989_c2

/-- One vertical step of the discretization of `∂ᵧ F = i ∂ₓ F`, with mesh ratio `ratio`. -/
noncomputable def centeredStep (ratio : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  u j + (Complex.I / (2 * (ratio : ℂ))) * (u (j + 1) - u (j - 1))

/-- The approximation at `x + i y` on the mesh with `n + 1` vertical steps. -/
noncomputable def march (f : ℝ → ℂ) (x y ratio : ℝ) (n : ℕ) : ℂ :=
  ((centeredStep ratio)^[n + 1])
    (fun j : ℤ => f (x + (j : ℝ) * (ratio * (y / (n + 1 : ℕ))))) 0

theorem main : ∀ ratio : ℝ, 0 < ratio →
    (∀ (n : ℕ) (j : ℤ), ((centeredStep ratio)^[n] (fun k : ℤ => (-Complex.I) ^ k)) j =
      ((1 + 1 / ratio : ℝ) : ℂ) ^ n * (-Complex.I) ^ j) ∧
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (u : ℤ → ℂ), (∀ j, ‖u j‖ ≤ 1) → ‖((centeredStep ratio)^[n] u) 0‖ ≤ C) ∧
    (∀ (α β : ℂ) (x y : ℝ) (n : ℕ),
      march (fun t => α * t + β) x y ratio n = α * ((x : ℂ) + (y : ℂ) * Complex.I) + β) := by
  sorry

end OMA.S_mo_483989_c2
