-- corrects: mo-131169
import Mathlib

/-!
# 周期三角范畴中的阿贝尔子范畴
https://mathoverflow.net/questions/131169

一种构造是寻找自同态环为域的对象。与其有限直和同构的对象构成
一个全阿贝尔子范畴。这个充分条件不保证每个周期三角范畴都有
这样的对象，也不要求所得子范畴是某个 t-结构的心。
-/

namespace OMA.S_mo_131169_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

def finiteSums {C : Type 1} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    (X : C) : ObjectProperty C :=
  fun Y => ∃ m : ℕ, Nonempty ((⨁ fun _ : Fin m => X) ≅ Y)

theorem main : ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive]
    [Pretriangulated C] [IsTriangulated C] (n : ℤ), 0 < n →
    (shiftFunctor C n ≅ 𝟭 C) → ∀ (K : Type) [Field K] (X : C),
    (K ≃+* End X) →
    finiteSums X X ∧ ¬ IsZero X ∧
    Nonempty (FGModuleCat.{0} K ≌ (finiteSums X).FullSubcategory) ∧
    Nonempty (Abelian (finiteSums X).FullSubcategory) := by sorry

end OMA.S_mo_131169_c2
