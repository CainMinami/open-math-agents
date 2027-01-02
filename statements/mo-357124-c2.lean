-- corrects: mo-357124
import Mathlib.Algebra.Order.Monoid.Defs

/-!
Diameter gap under isometric placement, https://mathoverflow.net/questions/357124
Credit: @pankajarm
Background result for Nandakumar R's proposed bound. For two sets with
attained diameters, any distance-preserving placements within mutual
covering radius r have diameters differing by at most r+r. We use only
symmetry and the triangle inequality. This applies to compact planar
regions but does not identify the extremal shapes.
-/

namespace OMA.S_mo_357124_c2

def diameter {X R : Type} [LE R] (d : X → X → R) (A : X → Prop) (a : R) :=
  (∀ x y, A x → A y → d x y ≤ a) ∧ (∃ x y, A x ∧ A y ∧ d x y = a)

def covered {X R : Type} [LE R] (d : X → X → R)
    (A B : X → Prop) (T U : X → X) (r : R) :=
  ∀ x, A x → ∃ y, B y ∧ d (T x) (U y) ≤ r

theorem main : ∀ (X R : Type) [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (d : X → X → R), (∀ x y, d x y = d y x) →
    (∀ x y z, d x z ≤ d x y + d y z) →
    ∀ (A B : X → Prop) (T U : X → X) (a b r : R),
      (∀ x y, d (T x) (T y) = d x y) → (∀ x y, d (U x) (U y) = d x y) →
      diameter d A a → diameter d B b →
      covered d A B T U r → covered d B A U T r →
      a ≤ b + (r+r) ∧ b ≤ a + (r+r) := by sorry

end OMA.S_mo_357124_c2
