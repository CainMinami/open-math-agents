-- corrects: oeis-a160845
import Mathlib

/-!
# 五行网格中经过至少两个格点的直线
https://oeis.org/A160845

采用原条目 f(m,n,1) 与 f(m,n,2) 的计数公式，按右端点的列 x 求和。
斜线取向右的本原步长 (d, ±h)，其中 d,h 正且互素。相距 k 步的点对
有 d ≤ x/k，每个斜率有 5-k*h 个纵向位置（自然数截断）。
一条含 r ≥ 2 个格点的直线贡献 r-1 对相邻点和 r-2 对隔一点的点，
两者相减恰计一次。两种斜率符号由因子 2 计入。竖线每列一条，
横线仅在至少两列时有五条。

生成函数按乘去分母后的逐项系数表述。分子九次项为 5，
故 Barker 的齐次递推从 n = 10 开始。
-/

namespace OMA.S_oeis_a160845_c2

def height (k d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 4, if Nat.gcd d (i+1) = 1 then ((5 - k*(i+1) : ℕ) : ℤ) else 0

def pairsAt (k x : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (x / k), height k (j+1)

def sequence (n : ℕ) : ℤ :=
  n + (if 2 ≤ n then 5 else 0 : ℤ) +
    2 * ∑ x ∈ Finset.range n, (pairsAt 1 x - pairsAt 2 x)

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 1 then 1 else if n = 2 then 26 else if n = 3 then 25 else if n = 4 then 40 else if n = 5 then 20 else if n = 6 then 16 else if n = 7 then 1 else if n = 9 then 5 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - lag 1 n - lag 3 n + lag 5 n + lag 7 n - lag 8 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+10) = sequence (k+9) + sequence (k+7) - sequence (k+5) - sequence (k+3) + sequence (k+2)) := by
  sorry

end OMA.S_oeis_a160845_c2
