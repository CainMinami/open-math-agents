-- corrects: mo-388902
import Mathlib

/-!
# Marden's identity as preservation of horosphere contact

In the upper half-space model of hyperbolic three-space, a horosphere
based at z in ℂ is a Euclidean sphere with centre (z,r) and radius r > 0,
with its boundary point removed. External tangency means that the
Euclidean distance between centres equals the sum of radii. For distinct
bases the contact point is automatically above the boundary plane.

Lift T to such spheres by moving each base by T and multiplying its
radius by the local length scale ‖T'‖. We prove that this lift preserves
and reflects external tangency, and that this property for all radii
is equivalent to Marden's formula at each pair of finite regular points.
The real square root of the norm equals the norm of a complex square root.

Source https://mathoverflow.net/questions/388902
-/

namespace OMA.S_mo_388902_c2

def tangent (z w : ℂ) (r s : ℝ) : Prop :=
  Real.sqrt (dist z w ^ 2 + (r - s) ^ 2) = r + s

theorem main : ∀ a b c d z w : ℂ, a * d - b * c = 1 → c * z + d ≠ 0 → c * w + d ≠ 0 →
    let T := fun x : ℂ => (a * x + b) / (c * x + d)
    let contact := ∀ r s : ℝ, 0 < r → 0 < s →
      (tangent z w r s ↔ tangent (T z) (T w) (r * ‖deriv T z‖) (s * ‖deriv T w‖))
    contact ∧ (contact ↔ dist (T z) (T w) =
      dist z w * Real.sqrt ‖deriv T z‖ * Real.sqrt ‖deriv T w‖) := by
  sorry

end OMA.S_mo_388902_c2
