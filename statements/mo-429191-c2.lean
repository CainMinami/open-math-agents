-- corrects: mo-429191
import Mathlib

/-!
MathOverflow 429191, All sieves form a set
https://mathoverflow.net/questions/429191

以 Type 0 表示 𝒰，以 Type 1 为容纳对象集的外层宇宙。仅要求 Hom 是
𝒰-小集。shrinkYoneda 将可表预层取值换成等价的 𝒰-小集。
SGA 4 的双射给出外层集合之间的对应。最后的存在命题说明，不能
把这里的集合性一般地加强为 𝒰-小性。
-/

namespace OMA.S_mo_429191_c2

open CategoryTheory

theorem main :
    (∀ (C : Type 1) [Category.{1} C] [LocallySmall.{0} C] (X : C),
      Small.{1} (Sieve X) ∧
      Small.{1} (Subobject (shrinkYoneda.{0}.obj X)) ∧
      Nonempty (Sieve X ≃ Subobject (shrinkYoneda.{0}.obj X))) ∧
    (∃ (C : Type 1) (cat : Category.{1} C) (loc : LocallySmall.{0} C) (X : C),
      ¬ Small.{0} (Sieve X)) := by sorry

end OMA.S_mo_429191_c2
