-- corrects: mo-111771
import Mathlib

/-!
Igor Rivin, MathOverflow 111771 (CC BY-SA 3.0).
https://mathoverflow.net/questions/111771

We interpret “decent” as a bound polynomial in the index for each fixed
subgroup order, with logarithmic exponent and absolute base factor 2.
This improves the generating tuple bound (k*l)^(floor(log₂ k)) for k > 2.
-/

open scoped Pointwise

namespace OMA.S_mo_111771_c2

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (k l : ℕ),
    H < ⊤ → Nat.card H = k → Nat.card G = k * l →
      (MulAction.stabilizer (MulAut G) (H : Set G)).index ≤
        (2 * l) ^ Nat.log 2 k := by sorry

end OMA.S_mo_111771_c2
