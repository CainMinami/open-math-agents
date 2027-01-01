-- corrects: oeis-a192238-c2
import Mathlib

/-!
The product named at https://oeis.org/A192238 is the rising factorial
x(x+1)⋯(x+n−1). Its reduction uses x² = x+1.
The entry's program uses different factors and its tabulated values differ
from those of the named product after the initial values 1, 0, 1.
The coefficient-pair construction is from oeis-a192238-c2.
This statement gives the recurrence for the named product at every index
n ≥ 2, including n = 2 with the empty product at index zero.
-/
namespace OMA.S_oeis_a192238_c3

/-- Multiply the reduced polynomial u+vx by x+k and replace x² by x+1. -/
def step (k : ℤ) (r : ℤ × ℤ) : ℤ × ℤ :=
  (k * r.1 + r.2, r.1 + (k + 1) * r.2)

/-- The constant and linear coefficients of the reduced product of the first n factors. -/
def reducedProduct : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => step n (reducedProduct n)

/-- The constant term of the reduced product. -/
def a (n : ℕ) : ℤ := (reducedProduct n).1

theorem main : ∀ n : ℕ, 2 ≤ n →
    a n - 2 * ((n : ℤ) - 1) * a (n - 1) +
      ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a192238_c3
