-- corrects: mo-223312
import Mathlib

/-!
# 独立均匀相位旋转信道的 Shannon 容量

原题 https://mathoverflow.net/questions/223312

每次使用信道时，输入为 X，输出为 exp(iθ) X + W。θ 在一周上均匀分布，
W 为功率 N 的零均值圆对称复高斯噪声，二者及输入相互独立。各次使用的
相位和噪声独立同分布。收发双方均不知道相位，故在取互信息前对相位积分。
把输入和输出都除以 √N 后，复平面上归一化噪声的 Lebesgue 密度为
exp(-‖w‖²)/π。下文以平面面积除以 π 为参考测度，信息单位为 nat/次。

结论给出仅需一维积分和有限维概率优化的收敛公式。每一级网格均允许零幅度，
其上端随分辨率趋向无穷，不要求存在有限支撑的最优输入。
-/

namespace OMA.S_mo_223312_c2

open MeasureTheory Filter
open scoped ENNReal Real Topology

/-- 一周上的均匀概率分布。 -/
noncomputable def phaseLaw : Measure (AddCircle (2 * π)) :=
  @AddCircle.haarAddCircle (2 * π) ⟨Real.two_pi_pos⟩

/-- 给定归一化复输入 x，归一化输出 y 相对平面面积除以 π 的条件密度。 -/
noncomputable def channel (x y : ℂ) : ℝ :=
  ∫ θ, Real.exp (-(‖y - (AddCircle.toCircle θ : ℂ) * x‖ ^ 2)) ∂phaseLaw

/-- 对输入概率律和给定输出处的正条件密度 f，令 m = E[f]，此式为 E[f log(f/m)]。
采用熵差形式可在每个输出点先做输入平均，再积分非负的 Jensen 差。 -/
noncomputable def infoGap {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  Real.negMulLog (∫ x, f x ∂μ) - ∫ x, Real.negMulLog (f x) ∂μ

/-- 给定归一化复输入分布，构造完整复输入与复输出的联合分布。 -/
noncomputable def joint (μ : Measure ℂ) : Measure (ℂ × ℂ) :=
  (μ.prod volume).withDensity (fun z => ENNReal.ofReal (channel z.1 z.2 / π))

/-- Shannon 互信息是联合分布相对于边缘分布乘积的 KL 散度。 -/
noncomputable def mutualInfo (μ : Measure ℂ) : ℝ≥0∞ :=
  InformationTheory.klDiv (joint μ) ((joint μ).fst.prod (joint μ).snd)

/-- 物理输入的平均功率，允许取无穷以排除发散的二阶矩。 -/
noncomputable def power (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ

/-- 无记忆信道的单字母 Shannon 容量。遍历所有满足功率约束的复输入概率律。 -/
noncomputable def capacity (S N : ℝ) : ℝ≥0∞ :=
  ⨆ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (_ : power μ ≤ ENNReal.ofReal S),
    mutualInfo (μ.map (fun x => x / (Real.sqrt N : ℂ)))

/-- 零阶修正 Bessel 函数的圆周积分表示。 -/
noncomputable def besselI0 (t : ℝ) : ℝ :=
  ∫ θ, Real.exp (t * (AddCircle.toCircle θ : ℂ).re) ∂phaseLaw

/-- 输入幅度 a 时，输出幅度 r 相对 2r dr 的密度。 -/
noncomputable def radial (a r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2 + a ^ 2)) * besselI0 (2 * r * a)

/-- 第 n 级网格的幅度为 0, 1/(n+1), …, n+1。 -/
abbrev Grid (n : ℕ) := Fin ((n + 1) ^ 2 + 1)

noncomputable def amplitude (n : ℕ) (i : Grid n) : ℝ :=
  (i.val : ℝ) / ((n : ℝ) + 1)

/-- 信噪比 ρ 下第 n 级有限概率向量的优化值。 -/
noncomputable def gridCapacity (ρ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (p : Measure (Grid n)) (_ : IsProbabilityMeasure p)
    (_ : (∫⁻ i, ENNReal.ofReal (amplitude n i ^ 2) ∂p) ≤ ENNReal.ofReal ρ),
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal
      (2 * r * infoGap p (fun i => radial (amplitude n i) r))

/-- 当噪声功率为正时，容量有限，恰在信号功率为零时为零，且等于幅度网格优化的极限。 -/
theorem main :
    ∀ S N : ℝ, 0 ≤ S → 0 < N →
      capacity S N < ∞ ∧ (capacity S N = 0 ↔ S = 0) ∧
      Tendsto (gridCapacity (S / N)) atTop (𝓝 (capacity S N)) := by
  sorry

end OMA.S_mo_223312_c2

