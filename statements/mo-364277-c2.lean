-- corrects: mo-364277
import Mathlib

/-!
MathOverflow 364277 第一问。用全忠实稠密函子表示稠密满子范畴。
第零层取其像，后继层允许任意有限范畴上的余极限，包括空图。
只比较有限余极限的迭代闭包和第一层，不额外加入收缩。
https://mathoverflow.net/questions/364277
-/

namespace OMA.S_mo_364277_c2

open CategoryTheory

def step {C : Type 1} [Category.{0} C] (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∃ (J : Type) (_ : SmallCategory J) (_ : FinCategory J),
    P.colimitsOfShape J X

theorem main :
    ∃ (C : Type 1) (_ : Category.{0} C) (D : Type) (_ : SmallCategory D) (F : D ⥤ C),
      IsLocallyFinitelyPresentable.{0} C ∧ F.Full ∧ F.Faithful ∧ F.IsDense ∧
      (∀ d, IsFinitelyPresentable.{0} (F.obj d)) ∧
      (let P := ObjectProperty.ofObj F.obj
       (⨆ n : ℕ, Nat.iterate step n P) ≠ step P) := by
  sorry

end OMA.S_mo_364277_c2
