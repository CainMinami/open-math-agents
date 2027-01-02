-- corrects: mo-105906
import Mathlib

namespace OMA.S_mo_105906_c2

/-!
以单个分离点的半范数能否生成给定拓扑来表述可赋范性。
群作用只要求轨道映射连续。S 可以是整个群，也可以是生成稠密子幺半群的集合。
交换性仅在所找到的有限维子空间上检验。
-/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
      [T2Space V] [LocallyConvexSpace ℝ V],
    ¬ Module.Finite ℂ V →
    (¬ ∃ p : Seminorm ℂ V, (∀ v, p v = 0 → v = 0) ∧
      WithSeminorms (fun _ : Unit => p)) →
    (∀ A : V →L[ℂ] V, Function.Bijective A →
      ((∃ z : ℂ, ∃ v : V, v ≠ 0 ∧ A v = z • v) ↔
        ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ Module.Finite ℂ W ∧
          ∀ v ∈ W, A v ∈ W)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (ρ : G →* (V ≃L[ℂ] V)), (∀ v : V, Continuous fun g => ρ g v) →
      ∀ S : Set G, Dense (Submonoid.closure S : Set G) →
      ((∃ v : V, v ≠ 0 ∧ ∀ g : G, ∃ z : ℂ, ρ g v = z • v) ↔
        ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ Module.Finite ℂ W ∧
          (∀ g ∈ S, ∀ v ∈ W, ρ g v ∈ W) ∧
          ∀ g ∈ S, ∀ h ∈ S, ∀ v ∈ W, ρ g (ρ h v) = ρ h (ρ g v))) := by
  sorry

end OMA.S_mo_105906_c2
