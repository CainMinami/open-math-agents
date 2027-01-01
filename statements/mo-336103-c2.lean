-- corrects: mo-336103
import Mathlib

/-!
For every degree, the least natural threshold for triple products of generating
subsets of the symmetric group is the integer part of half its order.
https://mathoverflow.net/questions/336103
-/

open Pointwise

namespace OMA.S_mo_336103_c2

theorem main :
    ∀ n : ℕ, IsLeast {t : ℕ | ∀ X : Finset (Equiv.Perm (Fin n)), t < X.card →
      Subgroup.closure (X : Set (Equiv.Perm (Fin n))) = ⊤ →
      X * X * X = Finset.univ} (n.factorial / 2) := by sorry

end OMA.S_mo_336103_c2
