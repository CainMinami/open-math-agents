-- corrects: mo-273758
import Mathlib

/-!
# Cyclic and separating vectors up to nonzero complex scalars

For a unital star representation, separation is relative to the domain algebra.
A unique ray of cyclic and separating vectors exists exactly when the
representation is faithful and the Hilbert space is one-dimensional.

Source: https://mathoverflow.net/questions/273758
-/

namespace OMA.S_mo_273758_c2

def CyclicSeparating {A H : Type} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : A →ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Prop :=
  Dense (Set.range fun a : A => π a ξ) ∧ ∀ a : A, π a ξ = 0 → a = 0

theorem main :
    ∀ (A H : Type) [CStarAlgebra A] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∃ ξ : H, ξ ≠ 0 ∧ CyclicSeparating π.toAlgHom ξ ∧
        ∀ η : H, η ≠ 0 → CyclicSeparating π.toAlgHom η →
          ∃ c : ℂ, c ≠ 0 ∧ η = c • ξ) ↔
      Function.Injective π ∧ ∃ v : H, v ≠ 0 ∧ ∀ w : H, ∃ c : ℂ, w = c • v := by
  sorry

end OMA.S_mo_273758_c2
