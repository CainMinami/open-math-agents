-- corrects: mo-449366
import Mathlib

/-!
原题 https://mathoverflow.net/questions/449366 提出用导数范数的对数凸性做 Jensen 插值。
这里检验这个具体猜想。对每个 Gagliardo–Nirenberg 插值三元组，允许单独选取正函数 F，
只要求它在三个指定点取相应范数值。若原帖的统一公式成立，当然也能满足这个要求。

分别考虑原式的 a = p 和通常使缩放关系成为仿射关系的 a = 1/p。反例取三个指数相同，
此时两种坐标只相差平移。这里讨论精确对数凸性，不否定带常数的插值不等式，
也不排除对其他辅助函数使用 Jensen 不等式。
-/

namespace OMA.S_mo_449366_c2

open MeasureTheory
open scoped ContDiff

/-- 在 n 维实欧氏空间中，Dᵇ f 的逐点范数。零阶给出 |f|。 -/
noncomputable def D {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (b : ℕ) (x : E) : ℝ := ‖iteratedFDeriv ℝ b f x‖

/-- 对所有光滑函数和有限指数的非退化 GN 插值三元组，询问能否以
    a(p) - b/n 为自变量构造对数凸的范数插值函数。 -/
def JensenProfile (a : ℝ → ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (j m : ℕ) (q p r θ : ℝ),
    let n : ℝ := Module.finrank ℝ E
    0 < n → ContDiff ℝ ∞ f → 0 < j → j < m →
    1 ≤ q → 1 ≤ p → 1 ≤ r → (j : ℝ) / m ≤ θ → θ < 1 →
    1 / p - j / n = (1 - θ) * (1 / q) + θ * (1 / r - m / n) →
    MemLp (D f 0) (ENNReal.ofReal q) μ →
    MemLp (D f j) (ENNReal.ofReal p) μ →
    MemLp (D f m) (ENNReal.ofReal r) μ →
    0 < lpNorm (D f 0) (ENNReal.ofReal q) μ →
    0 < lpNorm (D f j) (ENNReal.ofReal p) μ →
    0 < lpNorm (D f m) (ENNReal.ofReal r) μ →
    ∃ (s : Set ℝ) (F : ℝ → ℝ),
      a q ∈ s ∧ a p - j / n ∈ s ∧ a r - m / n ∈ s ∧
      (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => Real.log (F t)) ∧
      F (a q) = lpNorm (D f 0) (ENNReal.ofReal q) μ ∧
      F (a p - j / n) = lpNorm (D f j) (ENNReal.ofReal p) μ ∧
      F (a r - m / n) = lpNorm (D f m) (ENNReal.ofReal r) μ

theorem main : JensenProfile id ∨ JensenProfile (fun p => 1 / p) := by
  sorry

end OMA.S_mo_449366_c2
