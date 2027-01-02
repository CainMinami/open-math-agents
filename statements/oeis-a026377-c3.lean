-- corrects: oeis-a026377-c2
import Mathlib

/-!
https://oeis.org/A026377 gives the diagonal of the triangle at
https://oeis.org/A026374 and labels its first term 2.
The recurrence from oeis-a026377-c2 uses coefficients for a first label of 0.
In the entry's labels, each coefficient must therefore be evaluated two
indices earlier. The translated recurrence holds at every index with two
predecessors in the entry. The unshifted coefficients give residual 224
at index 4 and a negative residual at every index from 25 onward.
-/

namespace OMA.S_oeis_a026377_c3

/-- The triangle A026374, with zero entries outside the triangle. -/
def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => T 0 (k - 1) + T 0 k
  | n + 2, k => T (n + 1) (k - 1) + T (n + 1) k +
      (if n % 2 = 0 then T n (k - 1) else 0)

/-- The diagonal in the entry's labels, starting with a(2) = 1. -/
def a (n : ℕ) : ℤ := T (2 * n) ((n : ℤ) - 2)

/-- The residual when the printed coefficients are used with the entry's labels. -/
def residual (n : ℕ) : ℤ :=
  (n : ℤ) * (n + 4) * a n - 3 * ((n : ℤ) + 2) * (2 * n + 3) * a (n - 1) +
    5 * ((n : ℤ) + 2) * (n + 1) * a (n - 2)

theorem main :
    (∀ m : ℕ,
      ((m : ℤ) + 2) * (m + 6) * a (m + 4) -
        3 * ((m : ℤ) + 4) * (2 * m + 7) * a (m + 3) +
        5 * ((m : ℤ) + 4) * (m + 3) * a (m + 2) = 0) ∧
    residual 4 = 224 ∧
    (∀ n : ℕ, 25 ≤ n → residual n < 0) := by sorry

end OMA.S_oeis_a026377_c3
