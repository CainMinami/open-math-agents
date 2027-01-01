-- corrects: mo-137237
import Mathlib

/-!
The real hyperbolic plane SO₀(1,2)/SO(2) gives a counterexample to
https://mathoverflow.net/questions/137237 for every positive half-distance.
In the upper hyperboloid model the unit-speed axis is (cosh s, sinh s, 0).
At its midpoint s = a the unit perpendicular is (0,0,1), so the normal
geodesic is cosh t times the midpoint plus sinh t times that perpendicular.
This is also the translate of the normal geodesic at the origin by the
Lorentz boost of parameter a. The positive assertion is specific to H².
-/
namespace OMA.S_mo_137237_c2

noncomputable def expAtOrigin (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  (Real.cosh r, (Real.sinh r / r) * v.1, (Real.sinh r / r) * v.2)

noncomputable def hyperbolicDist (u v : ℝ × ℝ × ℝ) : ℝ :=
  Real.arcosh (u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2)

def bisector (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 ^ 2 - q.2.1 ^ 2 - q.2.2 ^ 2 = 1 ∧
    hyperbolicDist (1, 0, 0) q = hyperbolicDist (expAtOrigin (2*a, 0)) q}

noncomputable def expNormalAtMidpoint (a t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cosh a * Real.cosh t, Real.sinh a * Real.cosh t, Real.sinh t)

theorem main : ∀ a : ℝ, 0 < a →
    expAtOrigin '' {v : ℝ × ℝ | v.1 = a} ≠ bisector a ∧
    Set.range (expNormalAtMidpoint a) = bisector a := by sorry

end OMA.S_mo_137237_c2
