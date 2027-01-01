-- corrects: mo-256793
import Mathlib

/-!
MathOverflow 256793, “Colimits of algebras of an endofunctor”.
https://mathoverflow.net/questions/256793/colimits-of-algebras-of-an-endofunctor

可呈示强生成族本身不能保证余完备性，即使已有滤过余极限。
在原题中，只把推论 2.75 已给出的代数范畴可达性作为背景结论。
要求独立验证遗忘函子与每个小图的对角函子的解集条件，分别得到自由代数和
任意小余极限，避免在构造自由代数时预设代数范畴局部可呈示。
最后要求自由函子把底范畴的一组小强生成元送到同一基数下的可呈示强生成元。
-/

namespace OMA.S_mo_256793_c2
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

theorem main :
    (HasFilteredColimits (Discrete Bool) ∧
      (∃ P : ObjectProperty (Discrete Bool), ObjectProperty.Small.{0} P ∧
        P.IsStrongGenerator ∧ P ≤ ObjectProperty.isFinitelyPresentable.{0} (Discrete Bool)) ∧
      ¬ HasInitial (Discrete Bool)) ∧
    ∀ (C : Type 1) [Category.{0} C] (κ : Cardinal.{0}) [Fact κ.IsRegular]
      [IsCardinalLocallyPresentable C κ]
      (T : C ⥤ C) [T.IsCardinalAccessible κ]
      [IsAccessibleCategory.{0} (Algebra T)],
      SolutionSetCondition.{0} (Algebra.forget T) ∧
      (∀ (J : Type) [SmallCategory J],
        SolutionSetCondition.{0} (Functor.const J : Algebra T ⥤ (J ⥤ Algebra T))) ∧
      HasColimits (Algebra T) ∧
      (∃ (F : C ⥤ Algebra T) (_ : F ⊣ Algebra.forget T) (P : ObjectProperty C),
        ObjectProperty.Small.{0} P ∧ P.IsStrongGenerator ∧ P ≤ isCardinalPresentable C κ ∧
        ObjectProperty.Small.{0} (P.strictMap F) ∧ (P.strictMap F).IsStrongGenerator ∧
        P.strictMap F ≤ isCardinalPresentable (Algebra T) κ) ∧
      IsCardinalLocallyPresentable (Algebra T) κ := by sorry

end OMA.S_mo_256793_c2
