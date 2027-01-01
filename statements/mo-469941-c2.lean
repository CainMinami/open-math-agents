-- corrects: mo-469941
import Mathlib

/-!
# Jacobi's criterion for the cubic residuacity of 3

For every prime p congruent to 1 modulo 3 and every integral representation
4p = L² + 27M², the class of 3 is a cube modulo p exactly when 3 divides M.
Both signs of each coordinate are allowed.

Source: https://mathoverflow.net/questions/469941
-/

namespace OMA.S_mo_469941_c2

theorem main :
    ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ L M : ℤ, L ^ 2 + 27 * M ^ 2 = 4 * (p : ℤ) →
      ((∃ x : ZMod p, x ^ 3 = 3) ↔ 3 ∣ M) := by
  sorry

end OMA.S_mo_469941_c2
