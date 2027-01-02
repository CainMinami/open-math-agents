-- corrects: mo-181272
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Finding a smooth 6-manifold with a degenerating 2-form, https://mathoverflow.net/questions/181272
Credit: @pankajarm
The earlier statement gives a bijection of cones. The question asks for a form with prescribed
degeneracy. In Jiang's final comment take the affine chart (t,a,b) ↦ (a,ta,b,tb) of L ⊕ L.
Over the reals, pairs model complex numbers and the area form gives the standard symplectic
form, up to the fixed scalar in complex notation. The pullback kernel is zero off the zero
section and exactly the base tangent plane on it, as in Robert Bryant's rank-four description.
This local calculation works over any linearly ordered commutative ring. It does not address global extension or closedness.
-/

namespace OMA.S_mo_181272_c2

abbrev Plane (K : Type) := K × K
abbrev Tangent (K : Type) := Plane K × Plane K × Plane K

variable {K : Type} [CommRing K]

def area (u v : Plane K) : K := u.1 * v.2 - u.2 * v.1
def cmul (x y : Plane K) : Plane K :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def delta (t a s u : Plane K) : Plane K :=
  ((cmul a s).1 + (cmul t u).1, (cmul a s).2 + (cmul t u).2)
def pull (t a b : Plane K) (v w : Tangent K) : K :=
  area v.2.1 w.2.1 + area v.2.2 w.2.2 +
  area (delta t a v.1 v.2.1) (delta t a w.1 w.2.1) +
  area (delta t b v.1 v.2.2) (delta t b w.1 w.2.2)

theorem main : ∀ (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (t a b : Plane K) (v : Tangent K),
  (∀ w : Tangent K, pull t a b v w = 0) ↔
    v.2.1 = (0,0) ∧ v.2.2 = (0,0) ∧ (v.1 = (0,0) ∨ a = (0,0) ∧ b = (0,0)) := by sorry

end OMA.S_mo_181272_c2
