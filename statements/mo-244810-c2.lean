-- corrects: mo-244810
import Mathlib

/-!
Where should I look for computing the intersection homology of projective varieties?,
https://mathoverflow.net/questions/244810
Credit: @pankajarm
Background result for the asker's quintic X : f = x⁵ + y⁵ + z²wu² + x³y² = 0 in P⁴ (points given
by their affine coordinates in ℂ⁵). Along the singular line x = y = z = 0 the slice w = u = 1 of X
is z² + h(x, y) = 0, and along x = y = u = 0 the slice z = w = 1 is u² + h(x, y) = 0, with
h = x⁵ + x³y² + y⁵. Proved: these two slice identities; the slice surface z² + h = 0 is singular
only at the origin; p = x⁵ + x³ + 1 is separable, and h = y⁵ p(x/y) for y ≠ 0, so h is a product
of five distinct linear forms. This only describes the transversal singularity; the intersection
cohomology of X, the point where the two lines meet, and the comments' suggestions are not covered.
-/

namespace OMA.S_mo_244810_c2

open Polynomial

/-- The asker's quintic, in the coordinates `(x, y, z, w, u)`. -/
def F (x y z w u : ℂ) : ℂ := x ^ 5 + y ^ 5 + z ^ 2 * w * u ^ 2 + x ^ 3 * y ^ 2

/-- The binary quintic of the transversal slice. -/
def h (x y : ℂ) : ℂ := x ^ 5 + x ^ 3 * y ^ 2 + y ^ 5

theorem main :
    (∀ x y z : ℂ, F x y z 1 1 = z ^ 2 + h x y) ∧
    (∀ x y u : ℂ, F x y 1 1 u = u ^ 2 + h x y) ∧
    (∀ x y z : ℂ, (z ^ 2 + h x y = 0 ∧ 2 * z = 0 ∧ 5 * x ^ 4 + 3 * x ^ 2 * y ^ 2 = 0 ∧
        2 * x ^ 3 * y + 5 * y ^ 4 = 0) ↔ (x = 0 ∧ y = 0 ∧ z = 0)) ∧
    (X ^ 5 + X ^ 3 + 1 : ℂ[X]).Separable ∧
    (∀ x y : ℂ, y ≠ 0 → h x y = y ^ 5 * (X ^ 5 + X ^ 3 + 1 : ℂ[X]).eval (x / y)) := by
  sorry

end OMA.S_mo_244810_c2
