-- corrects: mo-438422
import Mathlib

/-!
Restriction of the heat semigroup on ℝⁿ vs the Dirichlet semigroup on a domain, https://mathoverflow.net/questions/438422
Credit: @pankajarm
This is a partial answer: for the half-line Ω = (0,∞) in dimension 1, with the Dirichlet heat kernel modelled by the
method-of-images formula G(t,x−y) − G(t,x+y), it proves S_Ω(t)f(x) < S_ℝ(t)f̃(x) at every x > 0 and t > 0, for every
f integrable on (0,∞), f ≥ 0 there, with ∫ f > 0. So equality never holds on the half-line for nonzero f ≥ 0.
General domains, dimensions n ≥ 2, sign-changing f and the capacity criterion for equality (Arendt, "Does diffusion
determine the body?", Cor. 3.9, cited by Jochen Glueck in the comments) are not covered.
-/

namespace OMA.S_mo_438422_c2

/-- Gaussian heat kernel on the line. -/
noncomputable def G (t z : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z ^ 2) / (4 * t))

/-- Heat semigroup on ℝ applied to `g`. -/
noncomputable def heatR (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, G t (x - y) * g y

/-- Dirichlet heat semigroup on (0,∞) (method of images) applied to `f`. -/
noncomputable def heatHalf (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), (G t (x - y) - G t (x + y)) * f y

theorem main : ∀ (t : ℝ) (f : ℝ → ℝ), 0 < t → MeasureTheory.IntegrableOn f (Set.Ioi 0) →
    (∀ y, 0 < y → 0 ≤ f y) → 0 < ∫ y in Set.Ioi (0 : ℝ), f y →
    ∀ x, 0 < x → heatHalf t f x < heatR t ((Set.Ioi (0 : ℝ)).indicator f) x := by sorry

end OMA.S_mo_438422_c2
