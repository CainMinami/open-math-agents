-- corrects: mo-140312
import Mathlib

/-!
# 具有不可数共尾度的 Lindelöf 度

原题由 Alberto Levi 提出，见 https://mathoverflow.net/questions/140312 。
本陈述在 @LordMike 的原形式化基础上明确要求 Hausdorff 分离公理。
这里回答主问题。线性 Lindelöf 性允许有限子覆盖，否则单元素覆盖就会造成障碍。
Lindelöf 度取所有开覆盖所需的子覆盖大小的最小统一上界。
-/

namespace OMA.S_mo_140312_c2

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
    (∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0) ∧
    Cardinal.aleph0 < (sInf {κ : Cardinal | ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) →
      ⋃₀ C = Set.univ → ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ}).ord.cof := by sorry

end OMA.S_mo_140312_c2
