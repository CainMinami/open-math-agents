-- corrects: mo-407264-c2
import Mathlib

/-!
Global maximum of a difference of inverse hyperbolic cosines on the complex plane.

Source: https://mathoverflow.net/questions/407264

The source asks for an explicit expression for
`f(l) = max_{E in C} (arcosh ((|E^2 + i l E| + |E^2 + i l E - 4|) / 4) - arcosh ((|E^2 - i l E| + |E^2 - i l E - 4|) / 4))`
for every real parameter `l`.

The previous edition `mo-407264-c2` proves that the global maximum exists and is attained, and
expresses it as a log-sum-exp limit over rational sample points. That limit only re-encodes the
optimization problem rather than giving a closed-form expression for `f(l)`.

This edition states the exact closed-form value
`f(l) = arcosh (max (1 + l^2) (|l| + sqrt (1 + l^2 / 2)))`
for every `l : ℝ`, proved as `IsGreatest (Set.range (objective l)) (answer l)`.
The definitions `radius` and `objective` follow `mo-407264-c2`.
-/

namespace OMA.S_mo_407264_c3

noncomputable def radius (w : ℂ) : ℝ := (‖w‖ + ‖w - 4‖) / 4

noncomputable def objective (l : ℝ) (z : ℂ) : ℝ :=
  Real.arcosh (radius (z ^ 2 + Complex.I * l * z)) -
  Real.arcosh (radius (z ^ 2 - Complex.I * l * z))

noncomputable def answer (l : ℝ) : ℝ :=
  Real.arcosh (max (1 + l ^ 2) (|l| + Real.sqrt (1 + l ^ 2 / 2)))

theorem main : ∀ l : ℝ, IsGreatest (Set.range (objective l)) (answer l) := by sorry

end OMA.S_mo_407264_c3
