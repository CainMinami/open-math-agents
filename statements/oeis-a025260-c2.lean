-- corrects: oeis-a025260
import Mathlib

/-!
A025260 (https://oeis.org/A025260), offset 1.
Mathar's recurrence fails at the first admissible index 5, where its
left side is 2, and holds at every index from 6 onward.
The convolution gives the fourth initial term 2. Adapted from @ivillar.
-/

namespace OMA.S_oeis_a025260_c2

theorem main : ∀ a : ℕ → ℚ, a 1 = 2 →
    a 2 = (-2) →
    a 3 = 1 →
    (∀ n : ℕ, 4 ≤ n → a n = ∑ k ∈ Finset.Icc 1 (n - 3), a k * a (n - k)) →
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℚ)) * a n + (6 - 4 * (n : ℚ)) * a (n - 1) +
        (-24 + 8 * (n : ℚ)) * a (n - 2) + (54 - 12 * (n : ℚ)) * a (n - 3) +
        (-24 + 4 * (n : ℚ)) * a (n - 4) = (if n = 5 then 2 else 0) := by
  sorry

end OMA.S_oeis_a025260_c2
