-- corrects: mo-319952
import Mathlib

namespace OMA.S_mo_319952_c2

/-- The finitely generated ring version. The PI has primitive integer coefficients
(no common divisor greater than one). The ambient left module is cyclic. -/
theorem main : ∀ (R : Type) [Ring R] [Nontrivial R],
    (∀ a b : R, (∀ x : R, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∃ F : Finset R, Subring.closure (F : Set R) = ⊤) →
    (∃ n : ℕ, ∃ p : FreeAlgebra ℤ (Fin n),
      (∀ d : ℕ, 1 < d → ¬ ∃ q, p = d • q) ∧
      ∀ f : Fin n → R, FreeAlgebra.lift ℤ f p = 0) →
    ∀ s : R, (∀ x : R, s * x = x * s) → IsRegular s → ¬ IsUnit s →
    ∀ (L : Type) [AddCommGroup L] [Module R L],
    (∃ v : L, ∀ x : L, ∃ a : R, a • v = x) →
    ∀ M : Submodule R L, (∀ x ∈ M, ∃ y ∈ M, s • y = x) →
    ∃ r : R, r ≠ 0 ∧ ∀ x ∈ M, r • x = 0 := by sorry

end OMA.S_mo_319952_c2
