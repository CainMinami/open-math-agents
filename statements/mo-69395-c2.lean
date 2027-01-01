-- corrects: mo-69395
import Mathlib

/-!
# 紧致带边界黎曼流形的体积熵

原题见 https://mathoverflow.net/questions/69395 。

取流形本身的万有覆盖，投影局部等距。底空间和覆盖空间都使用内蕴黎曼距离，
因此路径可以经过边界。覆盖空间的体积取同维 Hausdorff 测度，固定的归一化
因子不影响增长率。

体积熵定义为覆盖空间中球体积的对数除以半径在半径趋于无穷时的极限。
定理证明这个普通极限存在、有限且与球心无关。只计算提升边界的任意固定正宽度
邻域内的体积，或只数球内某一点的所有提升（该点也可以在边界上），增长率都相同。
-/

namespace OMA.S_mo_69395_c2

open Bundle Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology

/-- 内蕴球与区域 s 相交部分的体积增长率。取整个覆盖空间时，h 即体积熵。 -/
def HasVolumeGrowth (n : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : Set X) (x : X) (h : ℝ) : Prop :=
  (∀ᶠ r : ℝ in atTop, 0 < μH[(n : ℝ)] (ball x r ∩ s) ∧ μH[(n : ℝ)] (ball x r ∩ s) < ⊤) ∧
  Tendsto (fun r : ℝ => Real.log (μH[(n : ℝ)].real (ball x r ∩ s)) / r) atTop (𝓝 h)

/-- 球内底空间一点的提升个数的指数增长率。 -/
def HasLiftGrowth {X M : Type} [MetricSpace X] (p : X → M) (x : X) (b : M) (h : ℝ) : Prop :=
  (∀ r : ℝ, (ball x r ∩ p ⁻¹' {b}).Finite) ∧
  Tendsto (fun r : ℝ => Real.log ((ball x r ∩ p ⁻¹' {b}).ncard : ℝ) / r) atTop (𝓝 h)

theorem main :
    ∀ (n : ℕ) [NeZero n]
      (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ n) x)]
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡∂ n) x)] [IsRiemannianManifold (𝓡∂ n) M]
      (X : Type) [MetricSpace X] [SimplyConnectedSpace X]
      [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
      [RiemannianBundle (fun x : X => TangentSpace (𝓡∂ n) x)]
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : X => TangentSpace (𝓡∂ n) x)] [IsRiemannianManifold (𝓡∂ n) X]
      [MeasurableSpace X] [BorelSpace X]
      (p : X → M),
      ((𝓡∂ n).boundary M).Nonempty →
      IsCoveringMap p →
      (∀ x : X, ∃ U ∈ 𝓝 x, Isometry (U.domRestrict p)) →
      ∃ h : ℝ, 0 ≤ h ∧ ∀ x : X,
        HasVolumeGrowth n Set.univ x h ∧
        (∀ b : M, HasLiftGrowth p x b h) ∧
        ∀ δ : ℝ, 0 < δ →
          HasVolumeGrowth n (thickening δ (p ⁻¹' (𝓡∂ n).boundary M)) x h := by sorry

end OMA.S_mo_69395_c2
