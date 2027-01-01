-- corrects: mo-291001
import Mathlib

/-!
# A sufficient condition for noncommutative Noetherian domains
https://mathoverflow.net/questions/291001

Over a common central field, assume both domains have finite, relatively prime
dimensions. Finite-dimensional domains are division rings, so we present the
factors as division rings. Neither factor is required to be commutative.
The tensor product is already its own ring of fractions.
-/

namespace OMA.S_mo_291001_c2
open TensorProduct

theorem main :
    ∀ (K A B : Type) [Field K] [DivisionRing A] [DivisionRing B]
      [Algebra K A] [Algebra K B] [FiniteDimensional K A] [FiniteDimensional K B],
      Nat.Coprime (Module.finrank K A) (Module.finrank K B) →
      IsNoetherianRing (A ⊗[K] B) ∧ IsNoetherianRing (A ⊗[K] B)ᵐᵒᵖ ∧
      IsDomain (A ⊗[K] B) ∧ ∀ x : A ⊗[K] B, x ≠ 0 → IsUnit x := by sorry

end OMA.S_mo_291001_c2
