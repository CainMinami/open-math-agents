-- corrects: mo-239319-c2
import Mathlib

/-!
Explicit Green's function for the three-dimensional harmonic oscillator operator `Δ - ‖x‖²`.

Source: https://mathoverflow.net/questions/239319

The question asks to find an explicit Green's function (in closed form, or as an explicit
integral or series representation) for the differential operator `∇² - |x|²` on `ℝ³`, solving
`(∇² - |x|²) G(x, y) = δ³(x - y)`.

Edition `mo-239319-c2` only asserted abstract existence `∃ G : Space → (C₀(Space, ℝ) →L[ℝ] ℝ)`
of a bounded functional satisfying the distributional equation, omitting any explicit formula
or integral representation for the Green's function.

This edition defines the explicit three-dimensional Mehler heat kernel `mehlerKernel` and the
explicit integral representation `greenKernel x y = -∫ t in Set.Ioi 0, mehlerKernel t x y`,
and states that:
1. the integral defining `greenKernel x y` converges for every `x ≠ y`,
2. for every pole `y`, `x ↦ greenKernel x y` is globally integrable on `ℝ³`, and
3. for every pole `y` and every Schwartz test function `φ`, `greenKernel (·, y)` pairs
   integrably against `Δ φ - ‖x‖² * φ` to recover `φ y`.
-/

namespace OMA.S_mo_239319_c3

open MeasureTheory
open scoped SchwartzMap Laplacian RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The three-dimensional Mehler heat kernel for `exp (-t (-Δ + ‖x‖²))`. -/
noncomputable def mehlerKernel (t : ℝ) (x y : Space) : ℝ :=
  (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) *
    Real.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * t) - 2 * ⟪x, y⟫) /
      (2 * Real.sinh (2 * t))))

/-- Explicit integral representation of the Green's function for `Δ - ‖x‖²` on `ℝ³`. -/
noncomputable def greenKernel (x y : Space) : ℝ :=
  -∫ t in Set.Ioi (0 : ℝ), mehlerKernel t x y

theorem main :
    (∀ x y : Space, x ≠ y →
      IntegrableOn (fun t => mehlerKernel t x y) (Set.Ioi 0)) ∧
    (∀ y : Space, Integrable (fun x => greenKernel x y)) ∧
    (∀ y : Space, ∀ φ : 𝓢(Space, ℝ),
      Integrable (fun x => greenKernel x y * (Δ φ x - ‖x‖ ^ 2 * φ x)) ∧
      ∫ x : Space, greenKernel x y * (Δ φ x - ‖x‖ ^ 2 * φ x) = φ y) := by sorry

end OMA.S_mo_239319_c3
