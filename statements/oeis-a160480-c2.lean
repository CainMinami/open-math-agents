-- corrects: oeis-a160480
import Mathlib

/-!
# Beta triangle row sums
https://oeis.org/A160480 and https://oeis.org/A160481

For positive m, beta r m is BETA(r+1,m). The auxiliary column zero
supplies the factorial subtracted in the first column.
Herzog's conjecture is indexed below by k = n - 2.
-/

namespace OMA.S_oeis_a160480_c2

def beta : ℕ → ℕ → ℤ
  | r, 0 => (2 * r).factorial
  | 0, _ + 1 => 0
  | r + 1, m + 1 => (2 * (r : ℤ) + 1)^2 * beta r (m + 1) - beta r m

def rowSum (r : ℕ) : ℤ := ∑ j ∈ Finset.range r, beta r (j + 1)

theorem main : ∀ k : ℕ, rowSum (k + 1) =
    ((2 * k + 1).factorial : ℤ) - 2^(2 * k + 1) * (k + 1).factorial * k.factorial := by
  sorry

end OMA.S_oeis_a160480_c2
