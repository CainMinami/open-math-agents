-- corrects: mo-431806
import Mathlib

/-!
# 曲面同胚复合后保持拓扑传递性的充要条件

https://mathoverflow.net/questions/431806

用半平面图册允许空边界。对每个有非空前沿的正则开集，比较单步作用
前后改变集合归属的内部点。恰当的条件是扰动不能在任何这样的
切分上完全复制原映射逆向的非空穿越点集。轨道取双向迭代。
-/

namespace OMA.S_mo_431806_c2

open Set
open scoped Manifold

def crossings {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (h : S ≃ₜ S) (U : Set S) : Set S :=
  {x | x ∉ (𝓡∂ 2).boundary S ∧ ¬ (h x ∈ U ↔ x ∈ U)}

theorem main : ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (f g : S ≃ₜ S),
    (∀ x ∈ (𝓡∂ 2).boundary S, f x = x) →
    (∀ x ∈ (𝓡∂ 2).boundary S, g x = x) →
    (∃ x, DenseRange fun k : ℤ => (f ^ k) x) →
    ((∃ x, DenseRange fun k : ℤ => ((g * f) ^ k) x) ↔
      ∀ U : Set S, interior (closure U) = U → (frontier U).Nonempty →
        (crossings f.symm U).Nonempty → crossings g U ≠ crossings f.symm U) := by sorry

end OMA.S_mo_431806_c2
