-- corrects: mo-226692
import Mathlib

namespace OMA.S_mo_226692_c2

open scoped ContDiff Manifold Pointwise
open MulAction TopologicalSpace

/-!
https://mathoverflow.net/questions/226692

采用有限维、Hausdorff、第二可数的无边界光滑实流形。判据沿用原帖评论中
Goette 和 Gorodski 的等变投影思路，进一步只在 X 上给定一个光滑作用。
-/

/-- 子群使用继承的拓扑，并要求存在使包含映射成为光滑嵌入的 Lie 群结构。 -/
def LieSubgroup (d : ℕ) {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] (H : Subgroup G) : Prop :=
  ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) H),
    LieGroup (𝓡 k) ∞ H ∧
    Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ (Subtype.val : H → G)

/-- 原题的两个光滑传递作用及嵌套的 Lie 稳定子。 -/
def Simultaneous (m n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] : Prop :=
  ∃ (d : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (_ : LieGroup (𝓡 d) ∞ G)
      (_ : MulAction G X) (_ : MulAction G Y),
    ContMDiffSMul (𝓡 d) (𝓡 m) ∞ G X ∧ ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G Y ∧
    IsPretransitive G X ∧ IsPretransitive G Y ∧
    ∃ (x : X) (y : Y), stabilizer G x ≤ stabilizer G y ∧
      LieSubgroup d (stabilizer G x) ∧ LieSubgroup d (stabilizer G y)

/-- 连续开满射的所有纤维恰为一条集合轨道，且一条纤维的集合稳定子在该纤维上传递。
用任意集合截面检验平移后的纤维标号对群元和原标号联合光滑。截面本身无须连续。
这里无需给出 Y 上的作用，也不预设 X 上的作用传递。 -/
def FibreCriterion (m n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] : Prop :=
  ∃ (d : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (_ : LieGroup (𝓡 d) ∞ G)
      (_ : MulAction G X) (p : X → Y) (x : X),
    let B := p ⁻¹' {p x}
    ContMDiffSMul (𝓡 d) (𝓡 m) ∞ G X ∧
    Continuous p ∧ IsOpenMap p ∧ Function.Surjective p ∧
    orbit G B = Set.range (fun y : Y ↦ p ⁻¹' {y}) ∧
    (∀ a ∈ B, ∃ g ∈ stabilizer G B, g • x = a) ∧
    (∀ s : Y → X, Function.RightInverse s p →
      ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun z : G × Y ↦ p (z.1 • s z.2))) ∧
    LieSubgroup d (stabilizer G x) ∧ LieSubgroup d (stabilizer G B)

/-- 任意两个实流形能同时实现为具有嵌套稳定子的齐性空间，当且仅当满足上述纤维判据。 -/
theorem main : ∀ (m n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    [IsManifold (𝓡 m) ∞ X] [IsManifold (𝓡 n) ∞ Y],
    Simultaneous m n X Y ↔ FibreCriterion m n X Y := by
  sorry

end OMA.S_mo_226692_c2
