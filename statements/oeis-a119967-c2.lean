-- corrects: oeis-a119967
import Mathlib

/-!
OEIS A119967 (Paul Barry), https://oeis.org/A119967, offset 0.
We use the entry's explicit binomial transform, with a(0) = 1.
The target is R. J. Mathar's historical conjecture (2011-11-14)
as recorded in the problem brief. The revised recurrence dated
2026-12-14 has different coefficients and is outside this claim.
-/

namespace OMA.S_oeis_a119967_c2

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * k.choose (k / 2)

def residual (n : ℕ) : ℤ :=
  let z : ℤ := n
  (z + 2) * (z - 3) * (a n : ℤ)
    + (2 + 2 * z - z ^ 2) * (a (n - 1) : ℤ)
    + (3 * z - 5) * (z - 2) * (a (n - 2) : ℤ)
    - (z - 2) * (z - 3) * (a (n - 3) : ℤ)
    - (z - 2) * (z - 3) * (a (n - 4) : ℤ)

theorem main : ∀ n : ℕ, 4 ≤ n → residual n = 0 := by sorry

end OMA.S_oeis_a119967_c2
