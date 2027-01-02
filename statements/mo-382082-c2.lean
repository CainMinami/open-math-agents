-- corrects: mo-382082
import Mathlib

/-!
# MathOverflow 382082 · 阿贝尔幺半范畴的无界导出范畴

原题 https://mathoverflow.net/questions/382082 询问双加性张量能否诱导与三角结构
相容的额外结构。这里检验导出张量存在的必要条件。要求在整个无界 D(C) 上
存在双加性幺半结构，单位同构于原单位的零次单项复形，且分别固定任一变量后，
张量函子都与移位相容并保持 distinguished triangles。

这允许导出张量在一般零次对象上出现高阶同调，并未要求逐项张量保持拟同构。
若连上述条件都不能同时满足，则原假设不足以保证这种张量三角结构。
-/

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_382082_c2

def ExactInOneVariable (C : Type 1) [Category.{0} C] [Abelian C]
    [HasDerivedCategory.{1} C] (F : DerivedCategory C ⥤ DerivedCategory C) : Prop :=
  ∃ _ : F.CommShift ℤ, F.IsTriangulated

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Abelian C] [MonoidalCategory C]
      [MonoidalPreadditive C] [HasDerivedCategory.{1} C],
      ∃ _ : MonoidalCategory (DerivedCategory C),
        MonoidalPreadditive (DerivedCategory C) ∧
        Nonempty ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C) ≅ 𝟙_ (DerivedCategory C)) ∧
        ∀ Y : DerivedCategory C,
          ExactInOneVariable C (tensorRight Y) ∧ ExactInOneVariable C (tensorLeft Y) := by sorry

end OMA.S_mo_382082_c2
