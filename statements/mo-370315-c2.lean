-- corrects: mo-370315
import Mathlib

/-!
MathOverflow 370315. We give an affirmative construction in the symmetric case.
An unbiased tensor acts on families of arrows over bijections. Its invertible
singleton and flattening maps satisfy naturality, both unit triangles and the
three-level substitution law. Empty and binary families give the usual unit
and product. All small arities are allowed, including uncountable ones.
-/

namespace OMA.S_mo_370315_c2

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal

def dropLeft (I : Type) : (Σ _ : Unit, I) ≃ I :=
  ⟨fun p => p.2, fun i => ⟨(), i⟩, by rintro ⟨⟨⟩, i⟩; rfl, fun _ => rfl⟩

def dropRight (I : Type) : (Σ _ : I, Unit) ≃ I :=
  ⟨fun p => p.1, fun i => ⟨i, ()⟩, by rintro ⟨i, ⟨⟩⟩; rfl, fun _ => rfl⟩

structure InfTensor (C : Type*) [Category C] where
  T : {I : Type} → (I → C) → C
  act : ∀ {I J : Type} (X : I → C) (Y : J → C) (e : I ≃ J),
    (∀ i, X i ⟶ Y (e i)) → (T X ⟶ T Y)
  one : ∀ A : C, T (fun _ : Unit => A) ≅ A
  flat : ∀ {I : Type} {J : I → Type} (X : ∀ i, J i → C),
    T (fun i => T (X i)) ≅ T (fun p : Σ i, J i => X p.1 p.2)
  identity : ∀ {I : Type} (X : I → C),
    act X X (Equiv.refl I) (fun i => 𝟙 (X i)) = 𝟙 _
  composition : ∀ {I J K : Type} (X : I → C) (Y : J → C) (Z : K → C)
    (e : I ≃ J) (d : J ≃ K) (f : ∀ i, X i ⟶ Y (e i)) (g : ∀ j, Y j ⟶ Z (d j)),
    act X Y e f ≫ act Y Z d g = act X Z (e.trans d) (fun i => f i ≫ g (e i))
  one_nat : ∀ {A B : C} (f : A ⟶ B),
    act (fun _ : Unit => A) (fun _ : Unit => B) (Equiv.refl _) (fun _ => f) ≫
      (one B).hom = (one A).hom ≫ f
  flat_nat : ∀ {I K : Type} {J : I → Type} {L : K → Type}
    (X : ∀ i, J i → C) (Y : ∀ k, L k → C) (e : I ≃ K) (d : ∀ i, J i ≃ L (e i))
    (f : ∀ i j, X i j ⟶ Y (e i) (d i j)),
    act (fun i => T (X i)) (fun k => T (Y k)) e
      (fun i => act (X i) (Y (e i)) (d i) (f i)) ≫ (flat Y).hom =
    (flat X).hom ≫ act (fun p : Σ i, J i => X p.1 p.2)
      (fun p : Σ k, L k => Y p.1 p.2) (Equiv.sigmaCongr e d) (fun p => f p.1 p.2)
  left : ∀ {I : Type} (X : I → C),
    (flat (fun _ : Unit => X)).hom ≫
      act (fun p : Σ _ : Unit, I => X p.2) X (dropLeft I) (fun _ => 𝟙 _) =
    (one (T X)).hom
  right : ∀ {I : Type} (X : I → C),
    (flat (fun i (_ : Unit) => X i)).hom ≫
      act (fun p : Σ _ : I, Unit => X p.1) X (dropRight I) (fun _ => 𝟙 _) =
    act (fun i => T (fun _ : Unit => X i)) X (Equiv.refl _) (fun i => (one (X i)).hom)
  assoc : ∀ {I : Type} {J : I → Type} {K : ∀ i, J i → Type} (X : ∀ i j, K i j → C),
    (flat (fun i j => T (X i j))).hom ≫
      (flat (fun p : Σ i, J i => X p.1 p.2)).hom ≫
      act (fun p : Σ q : Σ i, J i, K q.1 q.2 => X p.1.1 p.1.2 p.2)
        (fun p : Σ i, Σ j, K i j => X p.1 p.2.1 p.2.2)
        (Equiv.sigmaAssoc K) (fun _ => 𝟙 _) =
    act (fun i => T (fun j => T (X i j)))
      (fun i => T (fun p : Σ j, K i j => X i p.1 p.2))
      (Equiv.refl _) (fun i => (flat (X i)).hom) ≫
      (flat (fun i (p : Σ j, K i j) => X i p.1 p.2)).hom

/-- Small coproducts give coherent tensors. The same laws also accommodate
addition with infinite values, which differs from the binary join. -/
theorem main :
    (∀ (C : Type 1) [Category.{1} C] [HasCoproducts.{0} C],
      ∃ M : InfTensor C, ∀ {I : Type} (X : I → C), M.T X = ∐ X) ∧
    (∃ M : InfTensor ℝ≥0∞, (∀ {I : Type} (X : I → ℝ≥0∞), M.T X = ∑' i, X i) ∧
      M.T (fun _ : Empty => 0) = 0 ∧
      (∀ X : Bool → ℝ≥0∞, M.T X = X false + X true) ∧
      M.T (fun _ : Bool => 1) ≠ (1 ⊔ 1 : ℝ≥0∞)) := by sorry

end OMA.S_mo_370315_c2
