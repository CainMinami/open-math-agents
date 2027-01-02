-- corrects: oeis-a299741
import Mathlib

/-!
OEIS A299741, William W. Collier, https://oeis.org/A299741
Include the coefficient assertion immediately preceding the conjecture.
In https://oeis.org/wiki/(1,2)-Pascal_triangle the entry in row d+r,
column r (zero based) lies on rising diagonal d+2r.
-/
namespace OMA.S_oeis_a299741_c2
open Polynomial

def a (i : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => (i : ℤ) + 2
  | j + 2 => ((i : ℤ) + 2) * a i (j + 1) - a i j

/-- `p[0] = 2`, `p[1] = X + 2`, `p[j] = p[j-1] * p[1] - p[j-2]`. -/
noncomputable def p : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => X + C 2
  | j + 2 => p (j + 1) * (X + C 2) - p j

/-- The (1,2) Pascal triangle in distances from the two edges, with apex 2. -/
def triangle : ℕ → ℕ → ℤ
  | 0, _ => 2
  | _ + 1, 0 => 1
  | d + 1, r + 1 => triangle d (r + 1) + triangle (d + 1) r

theorem main :
    (∀ i j : ℕ, a i j = (p j).eval (i : ℤ)) ∧
    (∀ j k : ℕ, (p j).coeff k =
      if k ≤ j then triangle (2 * k) (j - k) else 0) := by sorry

end OMA.S_oeis_a299741_c2
