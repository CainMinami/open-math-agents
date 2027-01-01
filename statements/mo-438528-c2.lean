-- corrects: mo-438528
import Mathlib

/-!
原题 https://mathoverflow.net/questions/438528 询问如何描述两类箭头的混合复合。
用等价 e 标识同一批对象的两套名字，以便两套 Hom 完全独立。
采用范畴复合的解释，要求右单位律以及 AAB、ABB 两种结合律。
这正是让 B 作用于 A 的可表函子族 A(-, e Y)，且作用对来源对象自然。
分类定理把所有这样的作用对应到对象映射固定为 e 的函子 B ⥤ A。
这里直接写出函子的箭头部分及其公理，避免对象等式的类型转换。
-/
namespace OMA.S_mo_438528_c2
open CategoryTheory

variable {A B : Type} [Category.{0} A] [Category.{0} B]

abbrev Mixed (e : B ≃ A) :=
  { m : ∀ (X : A) (Y Z : B), (X ⟶ e Y) → (Y ⟶ Z) → (X ⟶ e Z) //
    (∀ X Y f, m X Y Y f (𝟙 Y) = f) ∧
    (∀ W X Y Z (k : W ⟶ X) f g, m W Y Z (k ≫ f) g = k ≫ m X Y Z f g) ∧
    (∀ X Y Z T f g h, m X Z T (m X Y Z f g) h = m X Y T f (g ≫ h)) }

abbrev FixedFunctor (e : B ≃ A) :=
  { F : ∀ Y Z : B, (Y ⟶ Z) → (e Y ⟶ e Z) //
    (∀ Y, F Y Y (𝟙 Y) = 𝟙 (e Y)) ∧
    (∀ Y Z T g h, F Y T (g ≫ h) = F Y Z g ≫ F Z T h) }

theorem main :
    ∀ (A B : Type) [Category.{0} A] [Category.{0} B] (e : B ≃ A),
      ∃ E : Mixed e ≃ FixedFunctor e,
        ∀ (m : Mixed e) X Y Z f g, m.val X Y Z f g = f ≫ (E m).val Y Z g := by sorry

end OMA.S_mo_438528_c2
