-- corrects: mo-327844
import Mathlib

/-!
We take the moduli space in the groupoid sense, retaining all rational
isomorphisms. Its points include a vertex for each small algebraic closure.
The last assertion identifies the presenting groupoid up to equivalence
with the one-object groupoid of the absolute Galois group. Its nerve is
the standard bar model of K(G,1), with G regarded as a discrete group.
-/
open CategoryTheory
namespace OMA.S_mo_327844_c2

structure Closure where
  carrier : Type
  [field : Field carrier]
  [alg : Algebra ℚ carrier]
  [closed : IsAlgClosure ℚ carrier]

instance (L : Closure) : Field L.carrier := L.field
instance (L : Closure) : Algebra ℚ L.carrier := L.alg
instance (L : Closure) : IsAlgClosure ℚ L.carrier := L.closed

instance : Groupoid Closure where
  Hom L M := L.carrier ≃ₐ[ℚ] M.carrier
  id L := AlgEquiv.refl
  comp f g := f.trans g
  inv f := f.symm
  inv_comp f := AlgEquiv.symm_trans_self f
  comp_inv f := AlgEquiv.self_trans_symm f

abbrev G :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

noncomputable def space := SSet.toTop.obj (nerve Closure)

theorem main : PathConnectedSpace space ∧
    Nonempty (SingleObj G ≌ Closure) := by sorry

end OMA.S_mo_327844_c2
