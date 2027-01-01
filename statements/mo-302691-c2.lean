-- corrects: mo-302691
import Mathlib

/-!
MathOverflow 302691. We use the complex trace normalization on exponentials
suggested in review #186590. This distinguishes a determinant for the given
trace from a character of the positive Fuglede–Kadison determinant.
-/

namespace OMA.S_mo_302691_c2

/-- Finiteness and the projection halving characterization of type II₁.
Every projection splits into two orthogonal Murray–von Neumann equivalent
projections. No factoriality or normalization of the trace is needed. -/
def TypeII₁ (A : Type) [CStarAlgebra A] [WStarAlgebra A] : Prop :=
  (∀ v : A, star v * v = 1 → v * star v = 1) ∧
  ∀ p : A, IsStarProjection p → ∃ q r v : A,
    IsStarProjection q ∧ IsStarProjection r ∧ q * r = 0 ∧
    q + r = p ∧ star v * v = q ∧ v * star v = r

open scoped ComplexOrder NNReal

/-- No continuous multiplicative determinant with the complex exponential
law for a nonzero finite positive trace can take a value off the positive ray. -/
theorem main : ∀ (A : Type) [CStarAlgebra A] [WStarAlgebra A], TypeII₁ A →
    ∀ τ : A →L[ℂ] ℂ, (∀ a b, τ (a * b) = τ (b * a)) →
    (∀ a, 0 ≤ τ (star a * a)) → τ 1 ≠ 0 →
    ¬ ∃ D : Aˣ →* ℂ, Continuous D ∧
      (∀ (x : A) (u : Aˣ), (u : A) = NormedSpace.exp x → D u = Complex.exp (τ x)) ∧
      ∃ u, D u ∉ Set.range (fun t : ℝ≥0 => (t : ℂ)) := by sorry

end OMA.S_mo_302691_c2
