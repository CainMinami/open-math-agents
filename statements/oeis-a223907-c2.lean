-- corrects: oeis-a223907
import Mathlib

/-!
# A223907 第二类 poly-Cauchy 数的四阶公式
https://oeis.org/A223907

这是 Colin Barker 在 2013 年列出的恒等式，已有初等推导。
对负指标 -n，用上升阶乘的矩递推定义数列。具体地，对单项式 t^m
赋值 (m+j+1)^n，乘以 t 对应将平移量 j 加一，故带符号的上升阶乘
(-1)^r t(t+1)…(t+r-1) 在增加一阶时给出以下递推。
第一项结论对所有阶证明它与 OEIS 的 Stirling 表达式一致。
后两项保留原条目的起点 1，形式幂级数的分母常数项为 1。
-/

namespace OMA.S_oeis_a223907_c2

open PowerSeries

def moment : ℕ → ℕ → ℕ → ℤ
  | 0, n, j => ((j : ℤ) + 1)^n
  | r + 1, n, j => -(moment r n (j + 1) + (r : ℤ) * moment r n j)

def hatc (r n : ℕ) := moment r n 0

def a := hatc 4

noncomputable def A : PowerSeries ℤ := mk fun n => if n = 0 then 0 else a n

theorem main :
    (∀ r n : ℕ, hatc r n = (-1 : ℤ)^r *
      ∑ m ∈ Finset.range (r + 1), (Nat.stirlingFirst r m : ℤ) * ((m : ℤ) + 1)^n) ∧
    (∀ n : ℕ, 1 ≤ n → a n = 3 * 2 ^ (1 + n) + 3 * 2 ^ (1 + 2 * n) + 11 * 3 ^ n + 5 ^ n) ∧
      A * ((2 * X - 1) * (3 * X - 1) * (4 * X - 1) * (5 * X - 1)) =
        -2 * X * (1440 * X ^ 3 - 1346 * X ^ 2 + 396 * X - 37) := by sorry

end OMA.S_oeis_a223907_c2
