-- corrects: mo-423730
import Mathlib

/-!
MathOverflow 423730. Work in the intrinsic calculus of vector fields on
an arbitrary coordinate domain of a smooth manifold. A is the real algebra
of smooth functions, V the module of smooth vector fields, D their action
and B their commutator. The theorem works for any such algebraic data.
S sends X to S(X, ·), with no closedness or constancy assumed.
The spanning condition on differentials holds locally since the coordinate
differentials form a coframe. Both closedness and the Jacobi identity for
local smooth functions can be checked on these domains.
-/
namespace OMA.S_mo_423730_c2

variable {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

structure Calculus (A V : Type) [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V] where
  D : V →ₗ[A] (A →ₗ[ℝ] A)
  product : ∀ X f g, D X (f * g) = D X f * g + f * D X g
  B : V → V → V
  comm : ∀ X Y f, D (B X Y) f = D X (D Y f) - D Y (D X f)
  add_left : ∀ X Y Z, B (X + Y) Z = B X Z + B Y Z
  add_right : ∀ X Y Z, B X (Y + Z) = B X Y + B X Z
  mul_left : ∀ (a : A) X Y, B (a • X) Y = a • B X Y - D Y a • X
  mul_right : ∀ (a : A) X Y, B X (a • Y) = a • B X Y + D X a • Y
  S : V ≃ₗ[A] Module.Dual A V
  skew : ∀ X Y, S X Y = -S Y X

variable (C : Calculus A V)

def differential (f : A) : Module.Dual A V where
  toFun X := C.D X f
  map_add' X Y := by simp
  map_smul' a X := by simp

noncomputable def ham (f : A) : V :=
  C.S.symm (algebraMap ℝ A (-(1 / 2)) • differential C f)

noncomputable def bracket (f g : A) : A := C.D (ham C f) g

/-- Cartan's formula for dS on three arbitrary vector fields. -/
def exterior (X Y Z : V) : A :=
  C.D X (C.S Y Z) + C.D Y (C.S Z X) + C.D Z (C.S X Y) -
  C.S (C.B X Y) Z - C.S (C.B Y Z) X - C.S (C.B Z X) Y

theorem main : ∀ {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]
    (C : Calculus A V), Submodule.span A (Set.range (differential C)) = ⊤ →
    ((∀ X Y Z, exterior C X Y Z = 0) ↔
      ∀ f g h, bracket C f (bracket C g h) + bracket C g (bracket C h f) +
        bracket C h (bracket C f g) = 0) := by
  sorry

end OMA.S_mo_423730_c2
