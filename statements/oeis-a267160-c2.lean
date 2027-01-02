-- corrects: oeis-a267160
import Mathlib

/-!
OEIS A267160, https://oeis.org/A267160
Robert Price's Mathematica program takes the centered 2n+1 cells of row n.
We evolve on the whole integer line and restrict only when counting.
Colin Barker's two conjectures are transcribed with the published bound.
The OEIS table itself gives a(12) = 19 while a(10)+a(8)-a(6) = 18.
This discrepancy agrees with the nonzero degree-12 numerator coefficient.
-/

namespace OMA.S_oeis_a267160_c2

/-- True denotes a black cell. The neighborhood is read left to right. -/
def cell : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i =>
    (107 : ℕ).testBit (4 * (cell n (i - 1)).toNat +
      2 * (cell n i).toNat + (cell n (i + 1)).toNat)

def a (n : ℕ) : ℕ :=
  ((List.range (2 * n + 1)).map (fun j => cell n ((j : ℤ) - n))).count false

open PowerSeries in
theorem main :
    (∀ n : ℕ, 11 < n → (a n : ℚ) = (a (n - 2) : ℚ) + (a (n - 4) : ℚ) - (a (n - 6) : ℚ)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      X * (2 + 2 * X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 6 + 4 * X ^ 7 + X ^ 8 - X ^ 9 - X ^ 10 + X ^ 11)) := by sorry

end OMA.S_oeis_a267160_c2
