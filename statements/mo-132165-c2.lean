-- corrects: mo-132165
import Mathlib

/-!
MathOverflow 132165, the requested case p = 1.
In each dimension at least three, seek a strictly smaller volume threshold
uniform over all full-dimensional linear images of the cross-polytope.
-/
namespace OMA.S_mo_132165_c2
open MeasureTheory

def ball (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}

theorem main : ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, 0 < c ∧ c < 2^n ∧
    ∀ A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), c ≤ (volume (A '' ball n)).toReal →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (fun i => (z i : ℝ)) ∈ A '' ball n := by sorry

end OMA.S_mo_132165_c2
