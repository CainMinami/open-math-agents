-- corrects: mo-195532
import Mathlib

/-!
# 同伦意义下的模作用能否提升为相容的左模作用？

原题 https://mathoverflow.net/questions/195532 允许选择对称幺半范畴及模型。
这里取笛卡尔积下的 1-型，用小群胚表示。离散交换幺半群 R 是其中的
E∞ 代数，作用映射 R × M → M 正是以 R 为指标的自函子族。
函子间的同伦是自然同构，故单位律和结合律在同伦范畴中成立的条件
分别是下方的两个 Nonempty 假设。

在此模型中，固定 R 的 LM^⊗ 结构可写为从单对象范畴 BR 到群胚
2-范畴的伪函子。乘法比较和单位比较须满足五边形及单位相容式。
映射空间是 1-型，所以这些同伦之间的相容性是等式。为反驳一般提升
断言，只需在此情形给出反例。允许用同伦的作用映射替换原映射，
也允许重新选择全部比较同构。
-/

namespace OMA.S_mo_195532_c2

open CategoryTheory

/-- 用乘积等式指定比较同构的目标，避免在五边形中显式搬运对象。 -/
structure CoherentLift {R : Type} [CommMonoid R] {M : Type} [Groupoid.{0} M]
    (F : R → M ⥤ M) where
  act : R → M ⥤ M
  comparison : ∀ r, F r ≅ act r
  unit : act 1 ≅ 𝟭 M
  mult : ∀ r s t : R, r * s = t → ((act s ⋙ act r) ≅ act t)
  left_unit : ∀ (r : R) (x : M),
    (mult 1 r r (one_mul r)).hom.app x = unit.hom.app ((act r).obj x)
  right_unit : ∀ (r : R) (x : M),
    (mult r 1 r (mul_one r)).hom.app x = (act r).map (unit.hom.app x)
  pentagon : ∀ (r s t u v w : R) (hrs : r * s = u) (hst : s * t = v)
      (hut : u * t = w) (hrv : r * v = w) (x : M),
    (mult r s u hrs).hom.app ((act t).obj x) ≫ (mult u t w hut).hom.app x =
      (act r).map ((mult s t v hst).hom.app x) ≫ (mult r v w hrv).hom.app x

theorem main :
    ∀ (R : Type) [CommMonoid R] (M : Type) [Groupoid.{0} M] (F : R → M ⥤ M),
      Nonempty (F 1 ≅ 𝟭 M) →
      (∀ r s : R, Nonempty ((F s ⋙ F r) ≅ F (r * s))) →
      Nonempty (CoherentLift F) := by sorry

end OMA.S_mo_195532_c2
