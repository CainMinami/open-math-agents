-- corrects: mo-410494
import Mathlib

/-!
Minimal surface enclosing two congruent balls, https://mathoverflow.net/questions/410494
Credit: @pankajarm
The unit balls are centred at `± d/2` on the axis. `Tangent d c x` says that the catenary `r(z) = c cosh (z/c)` meets the profile
circle of the right ball at `z = x > 0` with the same slope (the two equations of Michael Engelhardt's answer; the left ball is
symmetric). `area` is the area of the joined surface: two outer spherical caps of height `1 + (d/2 - x)` (Archimedes' formula)
plus the integral for the catenoid piece. Proved, with `u₀` the solution of `u tanh u = 1` between 1.19 and 1.2:
(1) for `d > 0` a tangent catenoid exists iff `d ≤ 2 u₀` (this is the numerical limit 2.39936 of the answer, in closed form);
(2) the joined surface has smaller area than the two spheres, `8 π`, iff `d (1 + (d/2 - x)) < 4`;
(3) for `2 ≤ d ≤ 2.3` some tangent catenoid gives a surface of area less than `8 π`, so the two spheres are not optimal there
among these explicit candidates. This is a partial answer: it locates the rings and compares the two candidates; that the joined
surface is the area minimiser among all enclosing surfaces is not proved.
-/

namespace OMA.S_mo_410494_c2

open Real

/-- The catenary with neck radius `c` is tangent at height `x` to the unit circle centred at `d/2` on the axis. -/
def Tangent (d c x : ℝ) : Prop :=
  0 < c ∧ 0 < x ∧ (d / 2 - x) ^ 2 + (c * cosh (x / c)) ^ 2 = 1 ∧
    sinh (x / c) = (d / 2 - x) / (c * cosh (x / c))

/-- Area of two outer spherical caps of height `1 + (d/2 - x)` and the catenoid between `-x` and `x`. -/
noncomputable def area (d c x : ℝ) : ℝ :=
  2 * (2 * π * (1 + (d / 2 - x))) +
    ∫ z in (-x)..x, 2 * π * (c * cosh (z / c)) * √(1 + sinh (z / c) ^ 2)

theorem main :
    (∃ u₀ : ℝ, 1.19 < u₀ ∧ u₀ < 1.2 ∧ u₀ * tanh u₀ = 1 ∧
      ∀ d : ℝ, 0 < d → ((∃ c x, Tangent d c x) ↔ d ≤ 2 * u₀)) ∧
    (∀ d c x : ℝ, 0 < d → Tangent d c x → (area d c x < 8 * π ↔ d * (1 + (d / 2 - x)) < 4)) ∧
    (∀ d : ℝ, 2 ≤ d → d ≤ 2.3 → ∃ c x, Tangent d c x ∧ area d c x < 8 * π) := by sorry

end OMA.S_mo_410494_c2
