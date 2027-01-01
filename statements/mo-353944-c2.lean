-- corrects: mo-353944
import Mathlib

/-!
# 强链、无界数与模有限包含偏序的深度

回答 https://mathoverflow.net/questions/353944 的配置问题。
若有长度 ω₂ 的强链，则 Depth(𝒫(ω)/Fin) 至少为 ℵ₂。
这里深度指严格良序链的基数上确界，结论直接给出链的见证。
ω₂ 中基数大于 ℵ₁ 的子集按原序
具有序型 ω₂，用可数集 ℕ × ℕ 表示 ω，取补集即可反转链的方向。
-/

namespace OMA.S_mo_353944_c2

open Cardinal

abbrev W₁ := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev W₂ := (ℵ_ 2 : Cardinal.{0}).ord.ToType

theorem main :
    (∀ (f : W₂ → W₁ → W₁),
      (∀ α β, α < β → {ξ | f β ξ ≤ f α ξ}.Finite) →
      (∃ (s : Set W₂) (A : s → Set (ℕ × ℕ)), ℵ₁ < #s ∧
        ∀ a b : s, a < b → (A a \ A b).Finite ∧ (A b \ A a).Infinite)) := by
  sorry

end OMA.S_mo_353944_c2
