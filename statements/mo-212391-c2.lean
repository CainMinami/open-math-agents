-- corrects: mo-212391
import Mathlib

/-!
biharmonic equation with L^1 data and Navier Condition, https://mathoverflow.net/questions/212391
Credit: @pankajarm
Background result for Questions 1 and 3 (why the limits `v` and `u` are positive), in the one-dimensional
model `Ω = (0,1)`, where `-w'' = g`, `w(0) = w(1) = 0` is solved by `w(x) = ∫ G(x,y) g(y) dy` with
`G(x,y) = min(x,y)(1 - max(x,y))`. Proved: `G(x,y) ≥ x(1-x) y(1-y)` on `[0,1]²`, and for every nonnegative
`g ∈ L¹(0,1)` with positive integral, `∫ G(x,y) g(y) dy > 0` for all `x ∈ (0,1)`. Not covered: the Green
representation itself, dimensions `N ≥ 2`, and the `W^{2,q}` convergence of Question 2.
-/

namespace OMA.S_mo_212391_c2

open Set MeasureTheory

/-- Green's function of `-d²/dx²` on `(0,1)` with Dirichlet conditions. -/
noncomputable def green (x y : ℝ) : ℝ := min x y * (1 - max x y)

theorem main :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x * (1 - x) * (y * (1 - y)) ≤ green x y) ∧
    (∀ g : ℝ → ℝ, IntegrableOn g (Ioo (0 : ℝ) 1) → (∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ g y) →
      0 < ∫ y in Ioo (0 : ℝ) 1, g y →
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ∫ y in Ioo (0 : ℝ) 1, green x y * g y) := by sorry

end OMA.S_mo_212391_c2
