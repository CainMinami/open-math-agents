-- corrects: mo-377460
import Mathlib

/-!
MathOverflow 377460, automatic linearity under the opening definition.
The rank condition includes infinite-dimensional spaces and excludes dimension two.
Additivity is required on all commuting pairs, with no extra assumption on
the decomposition of an operator into its real and imaginary parts.
-/

namespace OMA.S_mo_377460_c2

open scoped ComplexOrder

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      3 ≤ Module.rank ℂ H →
      ∀ φ : (H →L[ℂ] H) → ℂ,
        (∀ (c : ℂ) A, φ (c • A) = c * φ A) →
        (∀ A, A.IsPositive → 0 ≤ φ A) →
        (∀ A B, A * B = B * A → φ (A + B) = φ A + φ B) →
        ∃ L : (H →L[ℂ] H) →ₗ[ℂ] ℂ, ∀ A, L A = φ A := by sorry

end OMA.S_mo_377460_c2
