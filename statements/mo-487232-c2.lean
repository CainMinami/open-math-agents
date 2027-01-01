-- corrects: mo-487232
import Mathlib

/-!
原题见 https://mathoverflow.net/questions/487232 。按提问者在评论中给出的定义域，
保留所有球平均有有限极限的点。图像由极限关系直接定义，无须给其他点赋值。

在欧氏空间中用 Hajłasz 的等价刻画定义 W^{1,2}，见 Piotr Hajłasz,
Geometric approach to Sobolev spaces and badly degenerated elliptic equations,
§2, https://sites.pitt.edu/~hajlasz/OriginalPublications/banach94.pdf 。
估计中的零测集只用于描述 Sobolev 类，不用于删减图像的定义域。
-/

namespace OMA.S_mo_487232_c2

open Filter MeasureTheory Metric
open scoped Topology

/-- 欧氏空间上的非齐次 Sobolev 空间 W^{1,2} 的逐点刻画。 -/
def IsW12 {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp u 2 volume ∧
  ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, MemLp g 2 volume ∧ (∀ x, 0 ≤ g x) ∧
    ∃ N : Set (EuclideanSpace ℝ (Fin n)), volume N = 0 ∧
      ∀ x ∉ N, ∀ y ∉ N, |u x - u y| ≤ dist x y * (g x + g y)

/-- 精细代表的图像。球的 Lebesgue 测度即为归一化因子 ωₙ rⁿ。 -/
def fineGraph {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | Tendsto (fun r : ℝ => ⨍ y in ball p.1 r, u y ∂volume) (𝓝[>] 0) (𝓝 p.2)}

/-- 对每个正维数及每个 W^{1,2} 函数，精细代表的图像是否道路连通？ -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
    IsW12 u → IsPathConnected (fineGraph u) := by sorry

end OMA.S_mo_487232_c2
