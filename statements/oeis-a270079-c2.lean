-- corrects: oeis-a270079
import Mathlib

/-!
# OEIS A270079 — Rule 62

来源 https://oeis.org/A270079 （OEIS Foundation，CC BY-SA 4.0）。
Colin Barker 于 2016 年 3 月 10 日提出递推式和生成函数猜想。
分子的十二次项为 -4 X^12，故齐次递推的起始下标修正为 13。

初始仅原点为黑色。每步同时更新整个整数平面，以中心位加上四邻之和的
两倍作为 62 的二进制位下标。每步最多向外传播一层，故第 n 步只需统计
曼哈顿距离不超过 n 的格点。每层分成四条各含一个端点的半开边。
-/

namespace OMA.S_oeis_a270079_c2

open PowerSeries

def rule (c l r b t : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * ((l.toNat + r.toNat) + (b.toNat + t.toNat)))

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => rule (state n x y) (state n (x - 1) y) (state n (x + 1) y)
      (state n x (y - 1)) (state n x (y + 1))

def a (n : ℕ) : ℤ :=
  (state n 0 0).toNat + ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1),
    let x : ℤ := i
    let y : ℤ := (d : ℤ) + 1 - i
    ((state n x y).toNat : ℤ) + (state n (-y) x).toNat +
      (state n (-x) (-y)).toNat + (state n y (-x)).toNat

theorem main :
    (∀ n : ℕ, 12 < n →
      a n = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) -
        a (n - 5) - a (n - 6) + a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      (1 + 4 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 6 -
       12 * X ^ 7 - X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 - 4 * X ^ 12 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a270079_c2
