-- corrects: mo-255902
import Mathlib

/-!
# Swinnerton-Dyer 的闭子群提升引理

原题 https://mathoverflow.net/questions/255902 询问引理 1 的归纳步骤。
这里陈述完整引理。两个包含关系均通过自然嵌入 SL₂ → GL₂ 表述，
模 p 的约化逐项作用于矩阵。
-/

namespace OMA.S_mo_255902_c2

open Matrix MatrixGroups

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
      ∀ G : Subgroup (GL (Fin 2) ℤ_[p]), IsClosed (G : Set (GL (Fin 2) ℤ_[p])) →
        (SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod p)).range ≤
          G.map (GeneralLinearGroup.map PadicInt.toZMod) →
        (SpecialLinearGroup.toGL (n := Fin 2) (R := ℤ_[p])).range ≤ G := by
  sorry

end OMA.S_mo_255902_c2
