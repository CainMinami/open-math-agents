-- corrects: mo-281097
import Mathlib

/-!
A counterexample over ℤ₂. For every algebra A the source is the product
of the unit groups of A[t]/(t²+1) and A[t]/(t²+5), i.e. two Weil
restrictions of Gₘ. The target is Gₘ. The product of the determinant
norms defines one morphism over ℤ (hence over ℤ₂) on all these points.

Both quadratic orders over ℤ₂ are full rings of integers, since replacing
t by s-1 gives Eisenstein polynomials at 2. For an induced torus the
unique parahoric is the product of the local unit groups (the kernel
of the componentwise valuation). Thus the two parahorics below are
exactly the images of integral points. The special fiber uses the
same orders, including their nilpotents after reduction.
-/
namespace OMA.S_mo_281097_c2
noncomputable section

abbrev Q (A : Type) [CommRing A] (d : ℕ) := QuadraticAlgebra A (-(d : A)) 0
abbrev G (A : Type) [CommRing A] := (Q A 1)ˣ × (Q A 5)ˣ

def phi (A : Type) [CommRing A] : G A →* Aˣ :=
  (Units.map QuadraticAlgebra.norm).comp (MonoidHom.fst _ _) *
  (Units.map QuadraticAlgebra.norm).comp (MonoidHom.snd _ _)

abbrev R := ℤ_[2]
abbrev F := ℚ_[2]

def extendQ (d : ℕ) : Q R d →+* Q F d where
  toFun x := ⟨x.re, x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

def sourceParahoric : Set (G F) :=
  Set.range fun x : G R =>
    (Units.map (extendQ 1).toMonoidHom x.1, Units.map (extendQ 5).toMonoidHom x.2)

def targetParahoric : Set Fˣ :=
  Set.range (Units.map (algebraMap R F).toMonoidHom)

theorem main :
    Function.Surjective (phi F) ∧ Function.Surjective (phi (ZMod 2)) ∧
    phi F '' sourceParahoric ≠ targetParahoric := by sorry

end
end OMA.S_mo_281097_c2
