-- corrects: oeis-a049828
import Mathlib

/-!
# OEIS A049828 的欧几里得分形

https://oeis.org/A049828 引用 Szöcs-Mihai 的 Discrete connections II、V。
作者在 VI 和 XII 中进一步描述了单位正方形内按连分数排列的递归子块。
https://mathticks.blogspot.com/2011/02/discrete-connections-part-vi.html
https://mathticks.blogspot.com/2011/05/discrete-connections-part-xii.html

这里将这种自相似性精确化为射影变换生成的闭集、每行的精确截面与 Hausdorff 极限。
先施行 R 再施行 p−1 次 L 得到第 p 个子块的变换
(x,y) ↦ (1/(p+x), (x+y)/(p+x))。K 的构造完全独立于余数和。
每个有限行取 K 在各网格点的最低值。内部网格点恰有两个高度，差为 gcd(n,k)/n。
-/

namespace OMA.S_oeis_a049828_c2

open Filter Topology

def T (n k : ℕ) : ℕ :=
  if _h : k = 0 then 0 else n % k + T k (n % k)
termination_by k
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

noncomputable def L (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (1 + z.1), z.2 / (1 + z.1))

noncomputable def R (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 / (1 + z.1), (z.1 + z.2) / (1 + z.1))

inductive Orbit : ℝ × ℝ → Prop where
  | origin : Orbit (0, 0)
  | left {z} : Orbit z → Orbit (L z)
  | right {z} : Orbit z → Orbit (R z)

def K : Set (ℝ × ℝ) := closure {z | Orbit z}

def row (n : ℕ) : Set (ℝ × ℝ) :=
  (fun k : ℕ => ((k : ℝ) / n, (T n k : ℝ) / n)) '' Set.Icc 1 n

theorem main :
    IsCompact K ∧ K = L '' K ∪ R '' K ∧
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ y : ℝ,
      ((k : ℝ) / n, y) ∈ K ↔
        y = (T n k : ℝ) / n ∨
        (k < n ∧ y = ((T n k : ℝ) + Nat.gcd n k) / n)) ∧
    Tendsto (fun n => Metric.hausdorffDist (row n) K) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a049828_c2
