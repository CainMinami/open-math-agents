-- corrects: mo-332806
import Mathlib

/-!
# MO 332806 — 截断跳跃 SDE 的独立乘积方案何时会失败？
https://mathoverflow.net/questions/332806

每个 Ω n 可取为第 n 个弱解的完整联合路径空间。X、Itô 积分过程、
跳测度 N 和可预测被积函数 G（已取左极限）均从同一条记录读取。
这里只研究给定弱解后的耦合问题。结论对满足积分等式的任意记录成立，
因此无需再用驱动噪声的分布或滤过条件，也不要求解是强解。

若独立乘积下没有一个固定时刻使两侧几乎必然都发散，那么每个固定时刻
的极限都是确定的，对所有保留边缘律的耦合均相同。此时任何右连续的
极限解都与确定路径不可区分。因此，只要某个耦合能得到非退化的右连续
全解，独立乘积就必有一个时刻使两侧几乎必然都发散。
-/

namespace OMA.S_mo_332806_c2
open MeasureTheory Filter Set
open scoped Topology

noncomputable def cutoffRHS (b : ℝ → ℝ) (ε : ℝ) (x ito : ℝ → ℝ)
    (G : ℝ × ℝ → ℝ) (N : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  x 0 + (∫ s in Ioc 0 t, b (x s)) + ito t +
    ∫ p in (Ioc 0 t ×ˢ {y : ℝ | ε < |y|}), G p ∂N

theorem main :
    ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
      (ε : ℕ → ℝ) (_ : ∀ n, 0 < ε n) (_ : Tendsto ε atTop (𝓝 0))
      (b : ℝ → ℝ) (X ito : ∀ n, Ω n → ℝ → ℝ)
      (G : ∀ n, Ω n → ℝ × ℝ → ℝ) (N : ∀ n, Ω n → Measure (ℝ × ℝ))
      (_ : ∀ n t, Measurable (fun w => X n w t)),
      let R := fun n w => cutoffRHS b (ε n) (X n w) (ito n w) (G n w) (N n w)
      (∀ n, ∀ᵐ w ∂μ n, ∀ t : ℝ, 0 ≤ t → X n w t = R n w t) →
      (∃ t : ℝ, 0 ≤ t ∧ ∀ᵐ w ∂Measure.infinitePi μ,
        (¬ ∃ a : ℝ, Tendsto (fun n => X n (w n) t) atTop (𝓝 a)) ∧
        (¬ ∃ a : ℝ, Tendsto (fun n => R n (w n) t) atTop (𝓝 a))) ∨
      (∃ z : ℝ → ℝ, ∀ (Q : Measure (∀ n, Ω n)) [IsProbabilityMeasure Q],
        (∀ n, MeasurePreserving (fun w => w n) Q (μ n)) →
        (∀ t : ℝ, 0 ≤ t → ∀ᵐ w ∂Q,
          Tendsto (fun n => X n (w n) t) atTop (𝓝 (z t)) ∧
          Tendsto (fun n => R n (w n) t) atTop (𝓝 (z t))) ∧
        ∀ Z : (∀ n, Ω n) → ℝ → ℝ,
          (∀ᵐ w ∂Q, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) →
          (∀ t : ℝ, 0 ≤ t → ∀ᵐ w ∂Q,
            Tendsto (fun n => X n (w n) t) atTop (𝓝 (Z w t))) →
          ∀ᵐ w ∂Q, ∀ t : ℝ, 0 ≤ t → Z w t = z t) := by sorry

end OMA.S_mo_332806_c2
