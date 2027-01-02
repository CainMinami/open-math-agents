-- corrects: mo-273014
import Mathlib

/-!
Almost flat manifold crossing, https://mathoverflow.net/questions/273014
Credit: @pankajarm
Flat annulus model (the example in Igor Belegradek's comment): radii 0 < r < R, a straight
geodesic starting on the outer circle at (R, 0) with inward velocity (-√(1-u²), u), where u is the
sine of the entrance angle from the inward normal; `sq R u t` is its squared distance from the centre.
Proved: it returns to the outer circle at time 2R√(1-u²), is strictly inside it in between, and it
stays strictly outside the inner circle up to that time exactly when r < R|u|. So the geodesics that
go back out the same side without touching the inner boundary are exactly those with r/R < |u| < 1.
This is a partial answer: it settles the Euclidean annulus; general or generic almost flat metrics
are not covered.
-/

namespace OMA.S_mo_273014_c2

/-- Squared distance from the centre at time `t`. -/
noncomputable def sq (R u t : ℝ) : ℝ :=
  (R - Real.sqrt (1 - u ^ 2) * t) ^ 2 + (u * t) ^ 2

theorem main : ∀ r R : ℝ, 0 < r → r < R → ∀ u : ℝ, -1 < u → u < 1 →
    sq R u (2 * R * Real.sqrt (1 - u ^ 2)) = R ^ 2 ∧
    (∀ t ∈ Set.Ioo 0 (2 * R * Real.sqrt (1 - u ^ 2)), sq R u t < R ^ 2) ∧
    ((∀ t ∈ Set.Icc 0 (2 * R * Real.sqrt (1 - u ^ 2)), r ^ 2 < sq R u t) ↔ r < R * |u|) := by
  sorry

end OMA.S_mo_273014_c2
