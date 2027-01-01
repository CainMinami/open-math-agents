-- corrects: mo-275590
import Mathlib

namespace OMA.S_mo_275590_c2

open Set Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff NNReal

/-!
原题 https://mathoverflow.net/questions/275590

用黎曼覆盖 proj : X → M 描述完备光滑黎曼流形 M。X 配备光滑黎曼度量，
其距离是路径长度的下确界。覆盖变换是光滑等距映射，故 X 的局部坐标
和度量沿 proj 下降到 M。要求 proj 局部等距，并要求 M 的距离满足由路径提升
给出的全局商距离公式。平凡群和恒等覆盖包括每个通常给出的完备黎曼流形。
球面的正则性是局部性质，等价于其原像在每个提升点的正则性。
-/

/-- 每点附近都是一个实值 C¹ 函数的正则零集，且导数在该邻域 Lipschitz。
非零微分给出余维一，即维数为 finrank ℝ E 减一。 -/
def C11Hypersurface (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ (F : E → ℝ) (U : Set E) (K : ℝ≥0),
    U ∈ 𝓝 (chartAt E x x) ∧ ContDiffOn ℝ 1 F U ∧
    LipschitzOnWith K (fderiv ℝ F) U ∧ fderiv ℝ F (chartAt E x x) ≠ 0 ∧
    ∀ y ∈ U, (chartAt E x).symm y ∈ S ↔ F y = 0

/-- 在完整的球面上逐点检验正则性。允许空的水平集。 -/
def AlmostAllSpheres (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X M : Type} [TopologicalSpace X] [ChartedSpace E X] [MetricSpace M]
    (proj : X → M) (p : M) : Prop :=
  ∀ᵐ t : ℝ ∂volume, C11Hypersurface E {x : X | dist p (proj x) = t}

/-- 任意维数的完备光滑黎曼流形上的普遍断言。群用加法记号，不要求交换。 -/
def GeneralAssertion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (X : Type) [MetricSpace X] [CompleteSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X]
    (M : Type) [MetricSpace M] [CompleteSpace M] (proj : X → M)
    (G : Type) [AddGroup G] [AddAction G X],
    IsAddQuotientCoveringMap proj G →
    (∀ g : G, Isometry (fun x : X ↦ g +ᵥ x) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : X ↦ g +ᵥ x)) →
    (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (proj y) (proj z) = dist y z) →
    (∀ x y, dist (proj x) (proj y) = Metric.infDist x (proj ⁻¹' {proj y})) →
    ∀ p : M, AlmostAllSpheres E proj p

/-- 充分条件为除可数个半径外，距离在每点附近可写成局部 C² 坐标的范数。
例如在中心点的测地正规坐标仍为正则且最短的区域可用此表达式。 -/
def RadialCoordinates (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type} [MetricSpace M] [ChartedSpace E M] (p : M) : Prop :=
  ∃ D : Set ℝ, D.Countable ∧ ∀ x : M, dist p x ∉ D →
    ∃ v : E → E, ContDiffAt ℝ 2 v (chartAt E x x) ∧
      Function.Surjective (fderiv ℝ v (chartAt E x x)) ∧
      ∀ᶠ y in 𝓝 (chartAt E x x), dist p ((chartAt E x).symm y) = ‖v y‖

/-- 一般断言为假。在上述径向坐标条件下，几乎所有半径的球面均为 C¹,¹ 超曲面。 -/
theorem main :
    ¬ GeneralAssertion ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E]
      (M : Type) [MetricSpace M] [CompleteSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      (p : M), RadialCoordinates E p → AlmostAllSpheres E id p := by sorry

end OMA.S_mo_275590_c2
