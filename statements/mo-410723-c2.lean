-- corrects: mo-410723
import Mathlib

/-!
# 光滑嵌入子流形空间上的概率测度
https://mathoverflow.net/questions/410723

在极大光滑图册中用局部切片定义嵌入子流形。模型 E × F 允许任意指定
维数 dim E 和余维数 dim F，包括两者均为正的情形。在非空子流形空间上，
用与开集相交的事件生成 σ-代数。

给定任意开覆盖，可测地为每个点选择一个经过它且包含在某个覆盖成员中的
子流形。选择依赖于坐标图和覆盖，对所有输入概率测度通用。开集的命中
概率介于该开集的质量与所有和它相交的覆盖成员之并的质量之间。
-/

namespace OMA.S_mo_410723_c2

open MeasureTheory Set
open scoped Manifold ContDiff

variable (E F M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace (E × F) M]

def submanifolds : Set (Set M) :=
  {S | S.Nonempty ∧ ∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E × F) ∞ M,
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      ∀ y ∈ V, (y ∈ S ↔ (e y).2 = (e x).2)}

def hit (U : Set M) : Set (submanifolds E F M) :=
  {S | (S.val ∩ U).Nonempty}

def hitGenerators : Set (Set (submanifolds E F M)) :=
  {H | ∃ U : Set M, IsOpen U ∧ H = hit E F M U}

def coverStar (C : Set (Set M)) (U : Set M) : Set M :=
  {x | ∃ V ∈ C, x ∈ V ∧ (V ∩ U).Nonempty}

theorem main :
    ∀ (E F M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace (E × F) M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E × F) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (C : Set (Set M)) (ho : ∀ V ∈ C, IsOpen V) (hc : ∀ x : M, ∃ V ∈ C, x ∈ V),
    letI : MeasurableSpace (submanifolds E F M) :=
      MeasurableSpace.generateFrom (hitGenerators E F M)
    ∃ s : M → submanifolds E F M, Measurable s ∧
      (∀ x, x ∈ (s x).val ∧ ∃ V ∈ C, (s x).val ⊆ V) ∧
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        ∃ ν : Measure (submanifolds E F M), IsProbabilityMeasure ν ∧ ν = μ.map s ∧
          ∀ U : Set M, IsOpen U →
            μ U ≤ ν (hit E F M U) ∧ ν (hit E F M U) ≤ μ (coverStar M C U) := by
  sorry

end OMA.S_mo_410723_c2
