-- corrects: oeis-a005310
import Mathlib

namespace OMA.S_oeis_a005310_c2

open PowerSeries

/-!
https://oeis.org/A005310/b005310.txt lists indices 0 through 8.
We leave every subsequent coefficient unrestricted. The denominator of
Plouffe's proposed ordinary generating function has constant term 1,
so clearing it preserves equivalence in the formal power series ring.
-/

/-- No integer sequence extending the published fermionic string state counts
can have the generating function conjectured by Simon Plouffe in 1992. -/
theorem main :
    ∀ a : ℕ → ℤ,
      a 0 = 2 → a 1 = 2 → a 2 = 6 → a 3 = 14 → a 4 = 30 →
      a 5 = 62 → a 6 = 126 → a 7 = 246 → a 8 = 472 →
      ((-1 + C (2 : ℤ) * X) * (X - 1)) * PowerSeries.mk a ≠
        C (2 : ℤ) * (1 - C (2 : ℤ) * X + C (2 : ℤ) * X ^ 2) := by sorry

end OMA.S_oeis_a005310_c2
