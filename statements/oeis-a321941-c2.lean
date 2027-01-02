-- corrects: oeis-a321941
import Mathlib

/-!
OEIS A321941（https://oeis.org/A321941）
Brent、Glasser、Guttmann，A Conjectured Integer Sequence Arising From the Exponential Integral，
https://arxiv.org/abs/1812.00316v4，猜想 10。

令 ρₙ = aₙ bₙ，pₙ = -2 n² ρₙ。由推论 9，pₙ 的渐近展开为
√n P(1/(64n))，其中 P 的第 k 个系数就是 rₖ = 64^k dₖ。
这里直接用论文式 (24) 所确定的形式展开刻画 P，常数项为 1。
在式 (24) 中把下标取为 n+3，代入 p 后约去公因子，得到
b pₙ₊₃ = (bc - 1)(c pₙ₊₂ - b pₙ₊₁) + c pₙ，
其中 b = 2 + 1/(n+1)，c = 2 + 1/(n+2)。
这与第 6 节逐项比较系数的递推等价。变量 X 表示 1/(64n)。
-/

namespace OMA.S_oeis_a321941_c2

open PowerSeries

noncomputable section

/-- 将 n 换为 n+1 时，X 变为 X/(1+64X)。 -/
def S : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom (HasSubst.of_constantCoeff_zero'
    (a := (X * (1 + 64 * X)⁻¹ : PowerSeries ℚ)) (by simp))

/-- Catalan 生成函数在 -16X 处的值。 -/
def H : PowerSeries ℚ :=
  rescale (-16 : ℚ) (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)

/-- 常数项为 1 的 √(1+64X)。 -/
def rootFactor : PowerSeries ℚ := 1 + 32 * X * H

/-- 以 √n 为公因子时，pₙ 到 pₙ₊₁ 的平移算子。 -/
def T (P : PowerSeries ℚ) : PowerSeries ℚ := rootFactor * S P

def multiplier : PowerSeries ℚ := 2 + 64 * X

def IsExpansion (P : PowerSeries ℚ) : Prop :=
  constantCoeff P = 1 ∧
    let b := S multiplier
    let c := S b
    b * T (T (T P)) = (b * c - 1) * (c * T (T P) - b * T P) + c * P

/-- 归一化展开存在且唯一，所有系数 rₖ 的既约分母均为 1。 -/
theorem main : (∃! P, IsExpansion P) ∧
    ∀ P, IsExpansion P → ∀ k : ℕ, (coeff k P).den = 1 := by sorry

end

end OMA.S_oeis_a321941_c2
