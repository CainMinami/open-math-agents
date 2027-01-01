-- corrects: mo-158496
import Mathlib

namespace OMA.S_mo_158496_c2

open Filter Manifold AlgebraicTopology
open scoped Topology ContDiff

/-!
原题未指定渐近收敛的精确定义。这里比较相同正向时间的两条轨道，
每对初值可有自己的收敛速度。紧致无边界光滑流形上光滑向量场的
全局流用 Flow 表示，并要求每条轨道都是该场的积分曲线。
即使有理 Euler 示性数为零，也不存在满足条件的处处非零场。
-/

noncomputable def eulerChar (M : Type) [TopologicalSpace M] (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
    (Module.finrank ℚ (((singularHomologyFunctor (ModuleCat ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) : ℤ)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
      eulerChar M (Module.finrank ℝ E) = 0 →
      ¬ ∃ (V : (x : M) → TangentSpace 𝓘(ℝ, E) x) (φ : Flow ℝ M),
        CMDiff ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
        (∀ x, V x ≠ 0) ∧
        (∀ x, IsMIntegralCurve (fun t ↦ φ t x) V) ∧
        (∀ x y, Tendsto (fun t ↦ dist (φ t x) (φ t y)) atTop (𝓝 0)) := by sorry

end OMA.S_mo_158496_c2
