-- corrects: mo-445443
import Mathlib

namespace OMA.S_mo_445443_c2

/-- 对紧致空间，Lebesgue 覆盖维数至少为 2 的开覆盖定义。
某个有限开覆盖的每个开细化都有三个不同的成员包含同一点。
由于紧致性，允许细化为无限覆盖与只考虑有限细化等价。 -/
def CoveringDimGE2 (X : Type) [TopologicalSpace X] : Prop :=
  ∃ U : Set (Set X), U.Finite ∧ (∀ u ∈ U, IsOpen u) ∧ (∀ x, ∃ u ∈ U, x ∈ u) ∧
    ∀ V : Set (Set X), (∀ v ∈ V, IsOpen v) → (∀ x, ∃ v ∈ V, x ∈ v) →
      (∀ v ∈ V, ∃ u ∈ U, v ⊆ u) →
      ∃ x : X, ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V,
        x ∈ a ∧ x ∈ b ∧ x ∈ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- 对 MathOverflow 445443 的一个充分条件是平面可嵌入性与覆盖维数至少为 2。
这里平面嵌入的方向为从 X 到平面。结论只要求方盘嵌入 X。 -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X],
    (∃ e : X → ℝ × ℝ, Topology.IsEmbedding e) → CoveringDimGE2 X →
    ∃ f : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → X, Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_445443_c2
