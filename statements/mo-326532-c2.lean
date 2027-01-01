-- corrects: mo-326532
import Mathlib

/-!
原题 https://mathoverflow.net/questions/326532 询问能否用共享采样至少达到二阶精度。
这里考察确定性点值求积的最坏情形，以函数求值次数计成本，允许精确实数运算。
仅用每周期至多两个未知跳点、总变差至多 2 的分段常数函数就能给出一阶下界。
因而在没有额外正则性或跳点信息时，不能统一保证二阶或谱精度。
-/

namespace OMA.S_mo_326532_c2

open Real Set

/-- 单位矩形脉冲的周期延拓。两端重合时为零函数。 -/
def Pulse (f : ℝ → ℝ) : Prop :=
  Function.Periodic f (2 * π) ∧
  ∃ a b : ℝ, -π ≤ a ∧ a ≤ b ∧ b ≤ π ∧
    ∀ t ∈ Ioc (-π) π, f t = if t ∈ Ioc a b then 1 else 0

/-- 采样点可随输入自适应选择。相同采样记录必须给出相同的整组输出。 -/
def UsesAtMost (n : ℕ) (A : (ℝ → ℝ) → Fin 32 → ℝ) : Prop :=
  ∀ f, Pulse f → ∃ s : Finset ℝ, s.card ≤ n ∧
    ∀ g, Pulse g → (∀ t ∈ s, g t = f t) → A g = A f

/-- 对每个频率分别给出绝对误差下界，故也适用于整组系数的最大误差。 -/
theorem main :
    ∀ (n : ℕ) (A : (ℝ → ℝ) → Fin 32 → ℝ), UsesAtMost n A →
    ∀ m : Fin 32, ∃ f, Pulse f ∧
      1 / (128 * ((n : ℝ) + 1)) ≤
        |A f m - (∫ t in (-π)..π, f t * cos ((m.val : ℝ) * t))| := by sorry

end OMA.S_mo_326532_c2
