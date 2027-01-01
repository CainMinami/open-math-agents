-- corrects: mo-251368
import Mathlib

/-!
# Harmonic Dirichlet series
https://mathoverflow.net/questions/251368

原题问这个级数对应什么已知函数。令 t = -log z，在正实数收敛域上给出两种表示。

* 1 + g(z) 是临界 Beta 分裂过程在时刻 t 的标记碎片质量分布在 1 处的 Cauchy 变换。
  按 Aldous 和 Janson 的 The Critical Beta-splitting Random Tree III 公式 (4.4)、
  (4.24)，用所有非负实数阶矩 exp(-t (ψ(1+q) - ψ(1))) 刻画该分布。
  这里用 digamma 差的部分分式展开定义指数，证明分布存在且唯一，并证明端点可积。
  https://arxiv.org/abs/2412.09655
* 1 + g(z) 也是广义超几何函数值 ₘFₘ₋₁(1-t/m,...,1-t/m; 1,...,1; 1) 的极限。
  按 DLMF 16.2.1，hyperTerm 用有限乘积写出 Pochhammer 系数 ((1-t/m)ₙ / n!)^m。
  命题同时要求对每个整数 m > t 证明相应的无穷级数收敛。
  https://dlmf.nist.gov/16.2

这两种表示不预设 g 有单独的通用名称。
-/

namespace OMA.S_mo_251368_c2

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def psiTerm (q : ℝ≥0) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1 + q)⁻¹

def TaggedLaw (t : ℝ) (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Prop :=
  ∀ q : ℝ≥0, ∃ a : ℝ, HasSum (psiTerm q) a ∧
    (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ (q : ℝ) ∂μ) = Real.exp (-t * a)

noncomputable def hyperTerm (t : ℝ) (m n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (1 - t / m + j) / ((j : ℝ) + 1)) ^ m

theorem main : ∀ z : ℝ, 0 < z →
    (Summable (fun n : ℕ => z ^ (harmonic (n + 1) : ℝ)) ↔ z < Real.exp (-1)) ∧
    (z < Real.exp (-1) →
      let t := -Real.log z
      let G := 1 + ∑' n : ℕ, z ^ (harmonic (n + 1) : ℝ)
      (∃! μ, TaggedLaw t μ) ∧
      (∀ μ, TaggedLaw t μ →
        (μ : Measure (Set.Icc (0 : ℝ) 1)) {1} = 0 ∧
        Integrable (fun x : Set.Icc (0 : ℝ) 1 => (1 - (x : ℝ))⁻¹) (μ : Measure (Set.Icc (0 : ℝ) 1)) ∧
        (∫ x : Set.Icc (0 : ℝ) 1, (1 - (x : ℝ))⁻¹ ∂μ) = G) ∧
      (∀ m : ℕ, t < m → Summable (hyperTerm t m)) ∧
      Tendsto (fun m => ∑' n, hyperTerm t m n) atTop (𝓝 G)) := by sorry

end OMA.S_mo_251368_c2
