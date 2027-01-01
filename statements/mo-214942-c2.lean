-- corrects: mo-214942
import Mathlib

/-!
Behavior of fundamental solution for parabolic equation on non compact complete riemannian
manifold, https://mathoverflow.net/questions/214942
Credit: @pankajarm

Background result, the model case `M = ℝ` with the heat equation: the Gaussian kernel
`G t x = exp(-x²/(4t)) / √(4πt)` is a fundamental solution with delta initial data. For `t > 0` it
has total mass `1`, it solves `∂ₜG = ∂ₓ²G` (stated through the first and second `x`-derivatives),
and `∫ G t (x₀ - x) g x dx → g x₀` as `t → 0⁺` for every integrable `g` continuous at `x₀`.
Not covered: general manifolds, uniqueness, and the operator characterization asked first.
-/

namespace OMA.S_mo_214942_c2

open Filter MeasureTheory
open scoped Topology

/-- The one-dimensional heat kernel. -/
noncomputable def G (t x : ℝ) : ℝ := Real.exp (-x ^ 2 / (4 * t)) / √(4 * Real.pi * t)

theorem main :
    (∀ t : ℝ, 0 < t → ∫ x, G t x = 1) ∧
    (∀ t : ℝ, 0 < t → ∀ x : ℝ,
      HasDerivAt (fun s => G s x) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * G t x) t ∧
      HasDerivAt (fun y => G t y) (-(x / (2 * t)) * G t x) x ∧
      HasDerivAt (fun y => -(y / (2 * t)) * G t y) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * G t x) x) ∧
    (∀ g : ℝ → ℝ, Integrable g → ∀ x₀ : ℝ, ContinuousAt g x₀ →
      Tendsto (fun t => ∫ x, G t (x₀ - x) * g x) (𝓝[>] 0) (𝓝 (g x₀))) := by
  sorry

end OMA.S_mo_214942_c2
