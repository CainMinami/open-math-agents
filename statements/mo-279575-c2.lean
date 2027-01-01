-- corrects: mo-279575
import Mathlib

/-!
The inverse of the digamma function (MathOverflow 279575).

We ask the digamma alternative of the question, allowing any real cut endpoint.
We use the classical partial fraction expansion of ψ, with the first two
terms separated and the factor z - 1 extracted from the remaining terms.
The inverse is taken on the positive real branch.
-/

namespace OMA.S_mo_279575_c2

noncomputable def psi (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + (1 - z⁻¹) + (1/2 - (z+1)⁻¹) +
    (z - 1) * ∑' n : ℕ, ((n : ℂ) + 3)⁻¹ * ((n : ℂ) + 2 + z)⁻¹

theorem main : ∃ (a : ℝ) (F : ℂ → ℂ),
    DifferentiableOn ℂ F {z | z.im ≠ 0 ∨ a < z.re} ∧
    (∀ z : ℂ, 0 < z.im → 0 < (F z).im) ∧
    (∀ y : ℝ, a < y → ∃ x : ℝ, 0 < x ∧ psi x = y ∧ F y = x) ∧
    (∀ x : ℝ, 0 < x → a < (psi x).re → F (psi x) = x) := by sorry

end OMA.S_mo_279575_c2
