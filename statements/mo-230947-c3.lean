-- corrects: mo-230947-c2

import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Category.BialgCat.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits

/-!
# Bott-Samelson theorem for simplicial Hopf algebras

Original source: https://mathoverflow.net/questions/230947

The question asks whether, for a (connected/reduced) pointed simplicial set `X`, the classical
Bott-Samelson isomorphism lifts to a canonical morphism of simplicial Hopf algebras between the
tensor algebra `T(FX_ab)` on the abelianization of Milnor's free group construction `FX` and the
integral group ring `ℤ[FX]` (with its standard group-ring simplicial Hopf algebra structure) that
is a homotopy equivalence of underlying simplicial sets.

The previous edition `mo-230947-c2` only addressed morphisms of simplicial rings without Hopf or
coalgebra structures and did not formalize simplicial homotopy equivalence or homology equivalence.
This corrected edition restores the full simplicial Hopf algebra, bialgebra, and homotopy/homology
content and gives the complete negative answer:

1. There exists a reduced pointed simplicial set `X` (the simplicial circle `Δ¹ / ∂Δ¹`, with
   `Subsingleton (X₀).X`) such that for EVERY simplicial Hopf algebra structure `A` on the
   simplicial ring `T(FX_ab)`:
   - every morphism of simplicial Hopf algebras `ψ : A ⟶ ℤ[FX]` collapses in degree 1 to the
     counit `a ↦ algebraMap ℤ _ (ε a)`, is not a simplicial homotopy equivalence, and does not
     induce an isomorphism on `H₁` (neither on `SSet.homology` nor on the `H₁` of the alternating
     face map complex);
   - every morphism of simplicial Hopf algebras `φ : ℤ[FX] ⟶ A` collapses in every degree to the
     augmentation `a ↦ algebraMap ℤ _ (aug a)`, is not a simplicial homotopy equivalence, and does
     not induce an isomorphism on `H₁` (in either sense).
2. The standard primitive functorial Hopf algebra structure `Tprim` exists on `T(F(-)_ab)`, with
   `Δ(u) = u ⊗ 1 + 1 ⊗ u`, `ε(u) = 0`, and `S(u) = -u` on generators `u = ι v`.
3. In every degree, for any pointed set `P` and any bialgebra structure on `T(F P_ab)` for which
   generators `ι v` are primitive, every bialgebra morphism `T(F P_ab) ⟶ ℤ[F P]` collapses to
   `a ↦ algebraMap ℤ _ (ε a)`.
4. In every degree, for any pointed set `P` and ANY bialgebra structure on `T(F P_ab)`, every
   bialgebra morphism `ℤ[F P] ⟶ T(F P_ab)` collapses to `a ↦ algebraMap ℤ _ (aug a)`.
5. Dropping the antipode, the diagonal (James) functorial bialgebra structure `Tdiag` on
   `T(F(-)_ab)` with `Δ(u) = u ⊗ 1 + 1 ⊗ u + u ⊗ u` and `ε(u) = 0` on `u = ι (cls x)` admits a
   natural, levelwise injective morphism of bialgebras `Tdiag ⟶ ℤ[F(-)]` sending `ι (cls x)` to
   `[x] - 1`.
6. However, whenever `x ≠ P.point`, no Hopf algebra structure on `T(F P_ab)` can realize this
   diagonal comultiplication and counit on `ι (cls x)`, since `1 + ι (cls x)` would have to be a
   unit in the tensor algebra.

The basic levelwise definitions `F`, `gen`, `F.map`, `Fab`, `cls`, `ZF`, `ZF.map`, `aug`, `T`, and
`T.map` are adapted from `mo-230947-c2`.
-/

namespace OMA.S_mo_230947_c3

open CategoryTheory Opposite Simplicial
open scoped TensorProduct

/-- Milnor's construction in one degree: the free group on the pointed set `P` modulo `point = 1`. -/
abbrev F (P : Pointed.{0}) : Type := PresentedGroup ({FreeGroup.of P.point} : Set (FreeGroup P.X))

/-- The element of `F P` given by `x : P`. -/
def gen (P : Pointed.{0}) (x : P.X) : F P := PresentedGroup.of x

/-- Functoriality of `F`. -/
def F.map {P Q : Pointed.{0}} (f : P ⟶ Q) : F P →* F Q :=
  PresentedGroup.toGroup (f := fun x => gen Q (f.toFun x)) (by
    rintro _ rfl
    rw [FreeGroup.lift_apply_of, f.map_point]
    exact PresentedGroup.one_of_mem rfl)

/-- The abelianization `F P_ab`, written additively. -/
abbrev Fab (P : Pointed.{0}) : Type := Additive (Abelianization (F P))

/-- The class in `F P_ab` of `x : P`. -/
def cls (P : Pointed.{0}) (x : P.X) : Fab P := Additive.ofMul (Abelianization.of (gen P x))

/-- The integral group ring `ℤ[F P]` and its functoriality. -/
abbrev ZF (P : Pointed.{0}) : Type := MonoidAlgebra ℤ (F P)

noncomputable def ZF.map {P Q : Pointed.{0}} (f : P ⟶ Q) : ZF P →+* ZF Q :=
  MonoidAlgebra.mapDomainRingHom ℤ (F.map f)

/-- The augmentation `ℤ[F P] → ℤ`. -/
noncomputable def aug (P : Pointed.{0}) : ZF P →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ (F P) 1

/-- Functoriality of `ZF` as a bialgebra (and Hopf algebra) homomorphism over `ℤ`. -/
noncomputable def ZF.mapBialg {P Q : Pointed.{0}} (f : P ⟶ Q) : ZF P →ₐc[ℤ] ZF Q :=
  BialgHom.ofAlgHom (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map f))
    (by
      apply MonoidAlgebra.algHom_ext'
      · ext; simp
      · ext)
    (by
      apply MonoidAlgebra.algHom_ext'
      · ext; simp
      · ext)

/-- The functor sending a pointed set `P` to the group Hopf algebra `ℤ[F P]`. -/
noncomputable def ZF_Hopf : Pointed.{0} ⥤ HopfAlgCat.{0} ℤ where
  obj P := HopfAlgCat.of ℤ (ZF P)
  map f := HopfAlgCat.ofHom (ZF.mapBialg f)
  map_id P := by
    have hmap_id : F.map (𝟙 P) = MonoidHom.id (F P) := by
      apply PresentedGroup.ext
      intro x
      exact PresentedGroup.toGroup.of _
    apply HopfAlgCat.hom_ext
    apply BialgHom.ext
    intro a
    change MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map (𝟙 P)) a = a
    simp [hmap_id]
  map_comp f g := by
    have hmap_comp : F.map (f ≫ g) = (F.map g).comp (F.map f) := by
      apply PresentedGroup.ext
      intro x
      change F.map (f ≫ g) (gen _ x) = F.map g (F.map f (gen _ x))
      simp [F.map, gen]
    apply HopfAlgCat.hom_ext
    apply BialgHom.ext
    intro a
    change MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map (f ≫ g)) a =
      MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map g) (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map f) a)
    simp [hmap_comp]

/-- The functor sending a pointed set `P` to the group bialgebra `ℤ[F P]`. -/
noncomputable def ZF_Bialg : Pointed.{0} ⥤ BialgCat.{0} ℤ where
  obj P := BialgCat.of ℤ (ZF P)
  map f := BialgCat.ofHom (ZF.mapBialg f)
  map_id P := by
    have hmap_id : F.map (𝟙 P) = MonoidHom.id (F P) := by
      apply PresentedGroup.ext
      intro x
      exact PresentedGroup.toGroup.of _
    apply BialgCat.hom_ext
    apply BialgHom.ext
    intro a
    change MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map (𝟙 P)) a = a
    simp [hmap_id]
    rfl
  map_comp f g := by
    have hmap_comp : F.map (f ≫ g) = (F.map g).comp (F.map f) := by
      apply PresentedGroup.ext
      intro x
      change F.map (f ≫ g) (gen _ x) = F.map g (F.map f (gen _ x))
      simp [F.map, gen]
    apply BialgCat.hom_ext
    apply BialgHom.ext
    intro a
    change MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map (f ≫ g)) a =
      MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map g) (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (F.map f) a)
    simp [hmap_comp]
    rfl

/-- The simplicial Hopf algebra `ℤ[FX]`. -/
noncomputable def ZF_sHopf (X : SimplexCategoryᵒᵖ ⥤ Pointed.{0}) :
    SimplicialObject (HopfAlgCat.{0} ℤ) :=
  X ⋙ ZF_Hopf

/-- The tensor algebra `T(F P_ab)` and its functoriality. -/
abbrev T (P : Pointed.{0}) : Type := TensorAlgebra ℤ (Fab P)

noncomputable def T.map {P Q : Pointed.{0}} (f : P ⟶ Q) : T P →+* T Q :=
  (TensorAlgebra.lift ℤ ((TensorAlgebra.ι ℤ).comp
    (MonoidHom.toAdditive (Abelianization.map (F.map f))).toIntLinearMap)).toRingHom

/-- The forgetful functor from simplicial Hopf algebras over `ℤ` to simplicial sets. -/
noncomputable def hopfToSSet : SimplicialObject (HopfAlgCat.{0} ℤ) ⥤ SSet.{0} :=
  (SimplicialObject.whiskering _ _).obj (forget (HopfAlgCat.{0} ℤ))

/-- The forgetful functor from Hopf algebras over `ℤ` to abelian groups. -/
def hopfToAbFunctor : HopfAlgCat.{0} ℤ ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of A
  map f := AddCommGrpCat.ofHom f.toBialgHom.toAlgHom.toRingHom.toAddMonoidHom

/-- The forgetful functor from simplicial Hopf algebras over `ℤ` to simplicial abelian groups. -/
noncomputable def hopfToSAb :
    SimplicialObject (HopfAlgCat.{0} ℤ) ⥤ SimplicialObject AddCommGrpCat.{0} :=
  (SimplicialObject.whiskering _ _).obj hopfToAbFunctor

/-- A morphism of simplicial sets is a simplicial homotopy equivalence. -/
def IsSimplicialHomotopyEquiv {A B : SSet.{0}} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))

theorem main :
    (∃ X : SimplexCategoryᵒᵖ ⥤ Pointed.{0},
      Subsingleton (X.obj (op ⦋0⦌)).X ∧
      ∀ (A : SimplicialObject (HopfAlgCat.{0} ℤ))
        (e : ∀ n, A.obj n ≃+* T (X.obj n)),
        (∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : A.obj n),
          e m ((A.map f).toBialgHom a) = T.map (X.map f) (e n a)) →
        (∀ ψ : A ⟶ ZF_sHopf X,
          (∀ a : A.obj (op ⦋1⦌),
            (ψ.app (op ⦋1⦌)).toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ a)) ∧
          ¬ IsSimplicialHomotopyEquiv (hopfToSSet.map ψ) ∧
          ¬ IsIso (SSet.homologyMap (hopfToSSet.map ψ) (AddCommGrpCat.of ℤ) 1) ∧
          ¬ IsIso (HomologicalComplex.homologyMap
            ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
              (hopfToSAb.map ψ)) 1)) ∧
        (∀ φ : ZF_sHopf X ⟶ A,
          (∀ n (a : ZF (X.obj n)),
            (φ.app n).toBialgHom a = algebraMap ℤ _ (aug _ a)) ∧
          ¬ IsSimplicialHomotopyEquiv (hopfToSSet.map φ) ∧
          ¬ IsIso (SSet.homologyMap (hopfToSSet.map φ) (AddCommGrpCat.of ℤ) 1) ∧
          ¬ IsIso (HomologicalComplex.homologyMap
            ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
              (hopfToSAb.map φ)) 1))) ∧
    (∃ (Tprim : Pointed.{0} ⥤ HopfAlgCat.{0} ℤ) (e : ∀ P, Tprim.obj P ≃+* T P),
      (∀ {P Q : Pointed.{0}} (f : P ⟶ Q) (a : Tprim.obj P),
        e Q ((Tprim.map f).toBialgHom a) = T.map f (e P a)) ∧
      (∀ (P : Pointed.{0}) (v : Fab P),
        let u := (e P).symm (TensorAlgebra.ι ℤ v)
        Bialgebra.comulAlgHom ℤ _ u =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
            Algebra.TensorProduct.includeRight (R := ℤ) u ∧
        Bialgebra.counitAlgHom ℤ _ u = 0 ∧
        HopfAlgebra.antipode ℤ u = -u)) ∧
    (∀ (P : Pointed.{0}) (B : BialgCat.{0} ℤ) (e : B ≃+* T P),
      (∀ v : Fab P,
        let u := e.symm (TensorAlgebra.ι ℤ v)
        Bialgebra.comulAlgHom ℤ _ u =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
            Algebra.TensorProduct.includeRight (R := ℤ) u) →
      ∀ (ψ : B ⟶ ZF_Bialg.obj P) (a : B),
        ψ.toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ a)) ∧
    (∀ (P : Pointed.{0}) (B : BialgCat.{0} ℤ), Nonempty (B ≃+* T P) →
      ∀ (φ : ZF_Bialg.obj P ⟶ B) (a : ZF P),
        φ.toBialgHom a = algebraMap ℤ _ (aug P a)) ∧
    (∃ (Tdiag : Pointed.{0} ⥤ BialgCat.{0} ℤ) (e : ∀ P, Tdiag.obj P ≃+* T P)
      (ψ : Tdiag ⟶ ZF_Bialg),
      (∀ {P Q : Pointed.{0}} (f : P ⟶ Q) (a : Tdiag.obj P),
        e Q ((Tdiag.map f).toBialgHom a) = T.map f (e P a)) ∧
      (∀ (P : Pointed.{0}) (x : P.X),
        let u := (e P).symm (TensorAlgebra.ι ℤ (cls P x))
        Bialgebra.comulAlgHom ℤ _ u =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
            Algebra.TensorProduct.includeRight (R := ℤ) u +
            Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u *
              Algebra.TensorProduct.includeRight (R := ℤ) u ∧
        Bialgebra.counitAlgHom ℤ _ u = 0 ∧
        (ψ.app P).toBialgHom u = (MonoidAlgebra.of ℤ _ (gen P x) - 1 : ZF P)) ∧
      (∀ P : Pointed.{0}, Function.Injective (ψ.app P).toBialgHom)) ∧
    (∀ (P : Pointed.{0}) (x : P.X), x ≠ P.point →
      ∀ (H : HopfAlgCat.{0} ℤ) (e : H ≃+* T P),
        let u := e.symm (TensorAlgebra.ι ℤ (cls P x))
        ¬ (Bialgebra.comulAlgHom ℤ _ u =
            Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
              Algebra.TensorProduct.includeRight (R := ℤ) u +
              Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u *
                Algebra.TensorProduct.includeRight (R := ℤ) u ∧
          Bialgebra.counitAlgHom ℤ _ u = 0)) := by
  sorry

end OMA.S_mo_230947_c3
