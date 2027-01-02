-- corrects: mo-472795
import Mathlib

/-!
取原题允许的非负分次子范畴，构造普通幺半结构。有限双积保证每条
对角线的直和存在。富集张量只需使用其在 Hom 对象上的作用及其在
全局元素上诱导普通张量的公式，因此无需另假设富集层面的相干律。
加法取自全局元素。结论指定整个带符号总张量结构，包括微分、态射、
单位及相干同构，并要求保持链同伦等价。
-/
namespace OMA.S_mo_472795_c2

open CategoryTheory Limits MonoidalCategory

theorem main :
    ∀ (R : Type) [CommRing R] (V : Type 1) [Category.{0} V]
      [MonoidalCategory V] [SymmetricCategory V] [Preadditive V]
      [Linear R V] [MonoidalPreadditive V]
      (C : Type 1) [Category.{0} C] [MonoidalCategory C]
      [EnrichedOrdinaryCategory V C] [Preadditive C]
      [HasZeroObject C] [HasFiniteBiproducts C],
    (∀ {X Y : C} (f g : X ⟶ Y),
      eHomEquiv V (f + g) = eHomEquiv V f + eHomEquiv V g) →
    ∀ t : ∀ X Y Z W : C, ((X ⟶[V] Y) ⊗ (Z ⟶[V] W)) ⟶ ((X ⊗ Z) ⟶[V] (Y ⊗ W)),
    (∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W),
      eHomEquiv V (f ⊗ₘ g) =
        (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V f ⊗ₘ eHomEquiv V g) ≫ t X Y Z W) →
    ∃ h : MonoidalPreadditive C,
      letI := h
      ∃ M : MonoidalCategory (ChainComplex C ℕ),
        M.toMonoidalCategoryStruct =
          HomologicalComplex.monoidalCategoryStruct C (ComplexShape.down ℕ) ∧
        (letI := M
         ∀ A B D E : ChainComplex C ℕ, HomotopyEquiv A B → HomotopyEquiv D E →
           Nonempty (HomotopyEquiv (A ⊗ D) (B ⊗ E))) := by sorry

end OMA.S_mo_472795_c2
