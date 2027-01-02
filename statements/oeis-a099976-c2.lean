-- corrects: oeis-a099976
import Mathlib

/-!
Mathar's odd-part conjecture at https://oeis.org/A099976 (July 11, 2024).
https://oeis.org/A063079 starts at index 1 and takes the odd indices of
https://oeis.org/A001790, the reduced numerators of the coefficients of
(1-x)^(-1/2). We compute the numerator by cancelling the gcd.
-/

namespace OMA.S_oeis_a099976_c2

def a (n : ℕ) : ℕ := Nat.choose (4 * n + 2) (2 * n + 1)

/-- A000265 removes the entire power of two. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

def a001790 (k : ℕ) : ℕ :=
  Nat.centralBinom k / Nat.gcd (Nat.centralBinom k) (4 ^ k)

def a063079 (j : ℕ) : ℕ := a001790 (2 * j - 1)

theorem main : ∀ n : ℕ, oddPart (a n) = a063079 (n + 1) := by sorry

end OMA.S_oeis_a099976_c2
