-- corrects: mo-239319
import Mathlib

/-!
A measure-valued Green kernel for the three-dimensional oscillator.
For every pole y, the bounded functional G y on C₀(ℝ³) solves
(Δ - |x|²) G y = δ_y in the distributional sense, tested on Schwartz functions.
Source https://mathoverflow.net/questions/239319
-/

namespace OMA.S_mo_239319_c2
open scoped ZeroAtInfty SchwartzMap Laplacian

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem main : ∃ G : Space → (C₀(Space, ℝ) →L[ℝ] ℝ), ∀ y : Space,
    ∀ φ : 𝓢(Space, ℝ), ∃ f : C₀(Space, ℝ),
    (∀ x : Space, f x = Δ φ x - ‖x‖ ^ 2 * φ x) ∧ G y f = φ y := by sorry

end OMA.S_mo_239319_c2
