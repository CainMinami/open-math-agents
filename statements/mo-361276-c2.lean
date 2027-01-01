-- corrects: mo-361276
import Mathlib

/-!
The question allows a choice of domain. On the ray [3, ∞), construct
a bijective solution fixing 3 for every positive iteration count.
Exclude all real power laws, even with unrestricted coefficient and exponent.
-/

namespace OMA.S_mo_361276_c2

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ f g : ℝ → ℝ, f 3 = 3 ∧
      (∀ x : ℝ, 3 ≤ x → 3 ≤ f x ∧ g (f x) = x) ∧
      (∀ y : ℝ, 3 ≤ y → 3 ≤ g y ∧ f (g y) = y) ∧
      (∀ x : ℝ, 3 ≤ x → HasDerivAt f (g^[n] x) x) ∧
      ¬ ∃ a b : ℝ, ∀ x : ℝ, 3 ≤ x → f x = a * x ^ b := by
  sorry

end OMA.S_mo_361276_c2
