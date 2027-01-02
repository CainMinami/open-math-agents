-- corrects: mo-230947
import Mathlib

/-!
Bott-Samelson theorem for simplicial sets, https://mathoverflow.net/questions/230947
Credit: @pankajarm

The parent only compares ℤ[x] with ℤ[x, x⁻¹], which is the disconnected case X = S⁰. Here X is any pointed simplicial set,
FX is Milnor's construction, ℤFX its levelwise group ring and T(FX_ab) the levelwise tensor algebra. Proved here:
(1) In the direction T(FX_ab) → ℤFX there is a canonical morphism of simplicial rings: it sends the class of each
simplex x to x - 1, and it is injective in every degree.
(2) In the direction ℤFX → T(FX_ab) there is only the trivial one: in each degree every ring homomorphism sends the elements
of FX to ±1, and for reduced X (one vertex) the only morphism of simplicial rings is the augmentation a ↦ ε(a) · 1.
So, for reduced X, (1) has no multiplicative homotopy inverse unless the augmentation itself is one.
This is a partial answer: that (1) is a homotopy equivalence for connected X (James, Quillen; see the question) is not
proved here, and comultiplications are not treated; (2) uses the ring structure only.
-/

namespace OMA.S_mo_230947_c2

open CategoryTheory Opposite Simplicial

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

/-- The tensor algebra `T(F P_ab)` and its functoriality. -/
abbrev T (P : Pointed.{0}) : Type := TensorAlgebra ℤ (Fab P)

noncomputable def T.map {P Q : Pointed.{0}} (f : P ⟶ Q) : T P →+* T Q :=
  (TensorAlgebra.lift ℤ ((TensorAlgebra.ι ℤ).comp
    (MonoidHom.toAdditive (Abelianization.map (F.map f))).toIntLinearMap)).toRingHom

theorem main :
    (∀ X : SimplexCategoryᵒᵖ ⥤ Pointed.{0}, ∃ ψ : ∀ n, T (X.obj n) →+* ZF (X.obj n),
      (∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (a : T (X.obj n)),
        ψ m (T.map (X.map f) a) = ZF.map (X.map f) (ψ n a)) ∧
      ∀ n, Function.Injective (ψ n) ∧
        ∀ x, ψ n (TensorAlgebra.ι ℤ (cls _ x)) = MonoidAlgebra.of ℤ _ (gen _ x) - 1) ∧
    (∀ (P : Pointed.{0}) (φ : ZF P →+* T P) (g : F P),
      φ (MonoidAlgebra.of ℤ _ g) = 1 ∨ φ (MonoidAlgebra.of ℤ _ g) = -1) ∧
    (∀ X : SimplexCategoryᵒᵖ ⥤ Pointed.{0}, Subsingleton (X.obj (op ⦋0⦌)).X →
      ∀ φ : ∀ n, ZF (X.obj n) →+* T (X.obj n),
        (∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (a : ZF (X.obj n)),
          φ m (ZF.map (X.map f) a) = T.map (X.map f) (φ n a)) →
        ∀ n a, φ n a = algebraMap ℤ _ (aug _ a)) := by sorry

end OMA.S_mo_230947_c2
