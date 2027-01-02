-- corrects: mo-389694
import Mathlib

/-!
# Regularization of the area under a hyperbola
https://mathoverflow.net/questions/389694

The post assigns zero to the cubic pole and Euler's constant to the simple
pole. We make the prescription precise by retaining the singular terms
through order 1/s in the weighted Laplace transform, discarding o(1/s).
This is a convention, not a claim of uniqueness among regularizations.
Real.sqrt extends the first integrand by zero below 1. Thus the gap
from the asymptote includes the initial triangle. Twice this sector
area gives the angle in the post's prescription. For comparison the
ordinary rapidity at (cosh u, sinh u) is log (cosh u + sinh u). We also
regularize its differential directly in the ordinate t = sinh u.
-/

namespace OMA.S_mo_389694_c2

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def transform (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t * f t * exp (-(s * t))

/-- The transform has cubic coefficient 2a and simple coefficient b.
The assigned area is the simple coefficient times Euler's constant. -/
def Regularizes (f : ℝ → ℝ) (a value : ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → IntegrableOn (fun t => t * f t * exp (-(s * t))) (Ioi 0)) ∧
  ∃ b : ℝ, Tendsto (fun s => s * (transform f s - 2 * a / s ^ 3))
    (𝓝[>] 0) (𝓝 b) ∧ value = b * eulerMascheroniConstant

theorem main :
    Regularizes (fun t => √(t ^ 2 - 1)) 1 (-eulerMascheroniConstant / 2) ∧
    Regularizes (fun t => t - √(t ^ 2 - 1)) 0 (eulerMascheroniConstant / 2) ∧
    Regularizes (fun t => 2 * (t - √(t ^ 2 - 1))) 0 eulerMascheroniConstant ∧
    Regularizes (fun t => (√(1 + t ^ 2))⁻¹) 0 eulerMascheroniConstant ∧
    (∀ u : ℝ, (∫ t in (0 : ℝ)..sinh u, (√(1 + t ^ 2))⁻¹) =
      log (cosh u + sinh u)) ∧
    Tendsto (fun u : ℝ => log (cosh u + sinh u)) atTop atTop ∧
    Regularizes (fun t => √(t ^ 2 + 1)) 1 (eulerMascheroniConstant / 2) := by sorry

end OMA.S_mo_389694_c2
