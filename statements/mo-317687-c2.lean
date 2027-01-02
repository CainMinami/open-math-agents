-- corrects: mo-317687
import Mathlib

/-!
# 有限域上两个子函数域的交
原题 https://mathoverflow.net/questions/317687

F 是一个有理函数域的有限扩张，故超越次数为一。
在这样的 F 里，子函数域恰为有限生成且含超越元的中间域。
-/

namespace OMA.S_mo_317687_c2

open IntermediateField

def SubFunctionField {k F : Type} [Field k] [Field F] [Algebra k F]
    (E : IntermediateField k F) : Prop :=
  E.FG ∧ ∃ x ∈ E, Transcendental k x

theorem main :
    ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F],
      (∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F) →
      ∀ E₁ E₂ : IntermediateField k F,
        SubFunctionField E₁ → SubFunctionField E₂ →
        Algebra.IsSeparable E₁ F → Algebra.IsSeparable E₂ F →
        SubFunctionField (E₁ ⊓ E₂) := by sorry

end OMA.S_mo_317687_c2
