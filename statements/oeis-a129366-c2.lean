-- corrects: oeis-a129366
import Mathlib

/-!
OEIS A129366 (https://oeis.org/A129366), corrected sixth-order recurrence.

The printed conjecture attributed to R. J. Mathar fails at n = 6.
This reconstruction retains the coefficient of n³ at every lag and the entire
coefficient at lag six. The lower-degree terms at lags zero through five
are reconstructed, not attributed to Mathar.
-/

namespace OMA.S_oeis_a129366_c2

/-- Catalan sum from ⌈n/2⌉ through n, written as a difference of prefixes. -/
def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), (catalan k : ℚ)) -
  ∑ k ∈ Finset.range ((n + 1) / 2), (catalan k : ℚ)

theorem main : ∀ n : ℕ, 6 ≤ n →
    let x : ℚ := n
    2*x*(x+1)*(6*x-77)*a n +
    4*x*(3*x^2+124*x-56)*a (n-1) +
    2*(6*x^3-499*x^2+2093*x-1884)*a (n-2) -
    12*(135*x^3-1123*x^2+3276*x-3152)*a (n-3) +
    8*(156*x^3-800*x^2+10*x+3279)*a (n-4) +
    16*(393*x^3-5008*x^2+20768*x-27888)*a (n-5) -
    32*(x-5)*(93*x-268)*(2*x-9)*a (n-6) = 0 := by sorry

end OMA.S_oeis_a129366_c2
