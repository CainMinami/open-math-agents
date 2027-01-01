-- corrects: mo-176720
import Mathlib

/-!
MathOverflow 176720, question 2. The product sup metric on the unit torus
makes open balls precisely products of equal-radius circular arcs, including
cubes crossing a period boundary. We use twice the radius as the cube scale
(the diameter at small scales). Radii above half a period give the whole torus.
The bound formulation of seminorm equivalence includes functions of infinite
BMO seminorm. The reverse inequality follows by restriction of the family.
-/

namespace OMA.S_mo_176720_c2

open MeasureTheory Metric

abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

noncomputable def avg {n : ℕ} (u : Torus n → ℝ) (s : Set (Torus n)) : ℝ :=
  (volume.real s)⁻¹ * ∫ y in s, u y

noncomputable def osc {n : ℕ} (u : Torus n → ℝ) (s : Set (Torus n)) : ℝ :=
  avg (fun y => |u y - avg u s|) s

theorem main : ∀ (n : ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (u : Torus n → ℝ), Integrable u volume → ∀ M : ℝ, 0 ≤ M →
    (∀ (x : Torus n) (t : ℝ), 0 < t → 2 * t ≤ r → osc u (ball x t) ≤ M) →
    ∀ (x : Torus n) (t : ℝ), 0 < t → osc u (ball x t) ≤ C * M := by
  sorry

end OMA.S_mo_176720_c2
