-- corrects: oeis-a061232
import Mathlib

/-!
OEIS A061232 counts primes in (n!, (n+1)!]. We use a(n+1)/a(n)
in Bouayoun's conjecture, consistent with the stated floor observation.
https://oeis.org/A061232
-/

namespace OMA.S_oeis_a061232_c2

def a (n : ℕ) : ℕ :=
  Nat.primeCounting (n+1).factorial - Nat.primeCounting n.factorial

theorem main : ∀ n : ℕ, 2 < n →
    (n : ℚ) + 1/2 ≤ (a (n+1) : ℚ) / a n ∧
    (a (n+1) : ℚ) / a n ≤ n + 2/3 := by sorry

end OMA.S_oeis_a061232_c2
