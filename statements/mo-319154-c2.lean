-- corrects: mo-319154
import Mathlib

/-!
The plane is ℂ with its real Euclidean structure and Lebesgue measure.
We ask for direct absorption by a constant depending on s and q, on smooth
compactly supported real test functions (in every W^{s,q} for finite q > 2).
No particular evolution equation, lower order remainder or normalization
was specified in the question. We require both displayed energies to be finite.
The homogeneous fractional derivative has symbol (2π|ξ|)^s in Mathlib's
Fourier convention. At order two we use its differential form −Δ.
The real Fréchet derivative has the Euclidean norm of the gradient.
-/
namespace OMA.S_mo_319154_c2

open MeasureTheory Laplacian
open scoped FourierTransform ContDiff

noncomputable def lambdaS (s : ℝ) (u : ℂ → ℝ) : ℂ → ℝ :=
  if s = 2 then -(Δ u)
  else fun x => (𝓕⁻ (fun ξ : ℂ =>
    ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) • 𝓕 (fun y => (u y : ℂ)) ξ) x).re

noncomputable def powerAbs (q : ℝ) (v : ℂ → ℝ) : ℂ → ℝ :=
  fun x => |v x| ^ (q / 2)

noncomputable def density (v : ℂ → ℝ) (x : ℂ) : ℝ :=
  ‖fderiv ℝ v x‖ ^ 2

theorem main : ∀ s q : ℝ, 1 < s → 2 < q → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : ℂ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    Integrable (density (lambdaS s u)) →
    Integrable (density (powerAbs q (lambdaS s u))) →
    (∫ x, density (lambdaS s u) x) ≤ C * ∫ x, density (powerAbs q (lambdaS s u)) x := by
  sorry

end OMA.S_mo_319154_c2
