-- corrects: oeis-a144437
import Mathlib

/-!
OEIS A144437 and A045944, https://oeis.org/A144437 and https://oeis.org/A045944.

We interpret "separatix" in the hydrogen array using the indices given by Curtz.
Row m lists the reduced numerators of 1/m² - 1/k² for k ≥ m.
A005563 uses index k-1, so its index 1 also means k = 2m.
This diagonal separates the two sides of the three-quarter series limit.
We include both flanking diagonals, in particular A045944 on the lower side.
The comparison is of energies, since reduction destroys numerator monotonicity.
-/

namespace OMA.S_oeis_a144437_c2

def a (m : ℕ) : ℕ := if m % 3 = 0 then 1 else 3

def rhombic (n : ℕ) : ℕ := n * (3*n + 2)

/-- Numerator after reducing (k² - m²)/(m² k²) for 1 ≤ m ≤ k. -/
def hydrogen (m k : ℕ) : ℕ :=
  (k^2 - m^2) / Nat.gcd (k^2 - m^2) (m^2 * k^2)

def energy (m k : ℕ) : ℚ := 1 / (m : ℚ)^2 - 1 / (k : ℚ)^2

theorem main : ∀ m : ℕ, 1 ≤ m →
    hydrogen m (2*m) = a m ∧
    hydrogen m (2*m-1) = rhombic (m-1) ∧
    hydrogen m (2*m+1) = (m+1)*(3*m+1) ∧
    ∀ k : ℕ, m ≤ k →
      (k < 2*m → energy m k < 3 / (4 * (m : ℚ)^2)) ∧
      (k = 2*m → energy m k = 3 / (4 * (m : ℚ)^2)) ∧
      (2*m < k → 3 / (4 * (m : ℚ)^2) < energy m k) := by
  sorry

end OMA.S_oeis_a144437_c2
