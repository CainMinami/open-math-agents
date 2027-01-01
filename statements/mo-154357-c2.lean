-- corrects: mo-154357
import Mathlib

/-!
For a fibre over k the affine open Spec R becomes Spec (E ⊗[k] R).
We compare reducedness globally and Galois descent of functions on these
affine opens. Over an imperfect field the single fibre Spec A → Spec k
(A an algebraic closure) exhibits both failures at once.
-/
namespace OMA.S_mo_154357_c2
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open AlgebraicGeometry (Scheme Spec)

noncomputable abbrev sp (k E : Type) [Field k] [Field E] [Algebra k E] :=
  Spec.map (CommRingCat.ofHom (algebraMap k E))

def Fixed (k E R : Type) [Field k] [Field E] [CommRing R] [Algebra k E] [Algebra k R]
    (z : E ⊗[k] R) : Prop :=
  ∀ σ : E ≃ₐ[k] E, Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k R) z = z

theorem main :
    (∀ (X Y : Scheme.{0}) (f : X ⟶ Y) (y : Y)
        (S A : Type) [Field S] [Field A]
        [Algebra (Y.residueField y) S] [Algebra (Y.residueField y) A]
        [IsSepClosure (Y.residueField y) S] [IsAlgClosure (Y.residueField y) A],
      let p := f.fiberToSpecResidueField y
      (AlgebraicGeometry.IsReduced (pullback p (sp (Y.residueField y) S)) ↔
        AlgebraicGeometry.IsReduced (f.fiber y)) ∧
      (AlgebraicGeometry.IsReduced (pullback p (sp (Y.residueField y) A)) →
        AlgebraicGeometry.IsReduced (pullback p (sp (Y.residueField y) S)))) ∧
    (∀ (k S : Type) [Field k] [Field S] [Algebra k S] [IsSepClosure k S]
        (R : Type) [CommRing R] [Algebra k R] (z : S ⊗[k] R),
      Fixed k S R z ↔ ∃! r : R, (1 : S) ⊗ₜ[k] r = z) ∧
    (∀ (k S A : Type) [Field k] [Field S] [Field A] [Algebra k S] [Algebra k A]
        [IsSepClosure k S] [IsAlgClosure k A] (p : ℕ) [ExpChar k p],
      (∃ c : k, ∀ t : k, t ^ p ≠ c) →
      IsReduced (S ⊗[k] A) ∧
      ∃ z : A ⊗[k] A, z ≠ 0 ∧ z ^ p = 0 ∧ Fixed k A A z ∧
        ¬ ∃ r : A, (1 : A) ⊗ₜ[k] r = z) := by sorry

end OMA.S_mo_154357_c2
