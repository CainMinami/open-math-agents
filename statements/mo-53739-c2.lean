-- corrects: mo-53739
import Mathlib

namespace OMA.S_mo_53739_c2

/-- A point transformation method for the nonlinear class in MathOverflow 53739.
Recognize the zero set of F by matching the acceleration and squared velocity
coefficients to p and its derivative r, with forcing h. Take primitives φ of p
and g with g'' = h. Then u = φ(y) - g has constant velocity w.
The two endpoint data determine its initial velocity m without shooting.
For every classical candidate (v = y', q = y''), the BVP is equivalent both
to the free particle IVP in these coordinates and to an IVP in the original
coordinates. This reduction does not assert solvability for arbitrary F. -/
theorem main :
    ∀ (F : ℝ → ℝ → ℝ → ℝ → ℝ) (φ p r g d h : ℝ → ℝ)
      (a b A B : ℝ), a < b →
    Function.Injective φ →
    (∀ z, HasDerivAt φ (p z) z) →
    (∀ z, HasDerivAt p (r z) z) →
    (∀ z, p z ≠ 0) →
    (∀ x ∈ Set.Icc a b, HasDerivAt g (d x) x) →
    (∀ x ∈ Set.Icc a b, HasDerivAt d (h x) x) →
    (∀ x ∈ Set.Icc a b, ∀ z s t : ℝ,
      F x z s t = 0 ↔ p z * t + r z * s ^ 2 = h x) →
    ∀ y v q : ℝ → ℝ,
    (∀ x ∈ Set.Icc a b, HasDerivAt y (v x) x) →
    (∀ x ∈ Set.Icc a b, HasDerivAt v (q x) x) →
    let u := fun x => φ (y x) - g x
    let w := fun x => p (y x) * v x - d x
    let m := ((φ B - g b) - (φ A - g a)) / (b - a)
    let ode := ∀ x ∈ Set.Icc a b, F x (y x) (v x) (q x) = 0
    let bvp := ode ∧ y a = A ∧ y b = B
    (bvp ↔ (∀ x ∈ Set.Icc a b, HasDerivAt u (w x) x ∧ HasDerivAt w 0 x) ∧
      u a = φ A - g a ∧ w a = m) ∧
    (bvp ↔ ode ∧ y a = A ∧ v a = (m + d a) / p A) := by
  sorry

end OMA.S_mo_53739_c2
