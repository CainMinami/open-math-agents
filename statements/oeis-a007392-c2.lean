-- corrects: oeis-a007392
import Mathlib

/-!
# OEIS A007392 — 带标号环上的严格三阶极大独立集

https://oeis.org/A007392
采用 R. Yanco 与 A. Bagchi 的 K-th order maximal independent sets in path and cycle
graphs (1994), Proposition 3.2 的环图局部刻画。
https://oeis.org/A007380/a007380_1.pdf

顶点按 0 到 n-1 编号。沿环相邻的入选顶点距离至少为 2 表示独立，至多为 3
表示不能再加入一个顶点。在此前提下，汉明距离至多 3 的增广只能是去掉一个点
再加入其左右邻点，恰好要求该点两侧的间距都是 3。严格性要求基数小于
环的独立数 ⌊n/2⌋，排除了单个间距 3 的三角形特例。空环及小环均无严格解。

直接计数顶点集，不对旋转取商。Mathar 的递推从 n = 13 起成立，
生成函数等式已清分母，保留了次数 10 和 12 处的非齐次项。
-/

namespace OMA.S_oeis_a007392_c2

open PowerSeries

/-- 从最小入选顶点出发，按顺序列出其余入选顶点。 -/
def vertices (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | d :: ds => i :: vertices (i + d) ds

/-- 检查内部间距以及两端与给定相邻间距的兼容性。 -/
def allowed (p q : ℕ) : List ℕ → Prop
  | [] => p + q ≤ 5
  | d :: ds => (d = 2 ∨ d = 3) ∧ p + d ≤ 5 ∧ allowed d q ds

/-- g 是跨越编号切口的间距。i < g 保证最后一个入选顶点小于 n。 -/
def strictThird (n : ℕ) (s : Finset ℕ) : Prop :=
  s.card < n / 2 ∧ ∃ (g i : ℕ) (ds : List ℕ),
    (g = 2 ∨ g = 3) ∧ i < g ∧ g + ds.sum = n ∧ allowed g g ds ∧
    s = (vertices i ds).toFinset

noncomputable def a (n : ℕ) : ℤ :=
  (Set.ncard {s : Finset ℕ | strictThird n s} : ℤ)

theorem main :
    (∀ n : ℕ, 13 ≤ n →
      a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6) - 2 * a (n - 7) + a (n - 9)) ∧
    (PowerSeries.mk (fun n => a n) * ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2) =
      (X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧)) := by
  sorry

end OMA.S_oeis_a007392_c2
