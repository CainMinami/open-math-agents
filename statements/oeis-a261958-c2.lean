-- corrects: oeis-a261958
import Mathlib

/-!
# A261958 的正方形生长与 Barker 的两个猜想
原题 https://oeis.org/A261958 与作者 Kival Ngaokrajang 的图示
https://oeis.org/A261958/a261958.pdf 。

取边长 4，初始正方形的对角线平行于坐标轴。所有中心的坐标都在 ℤ[√2]。
奇数步沿对角线使顶点与顶点接触，中心距为 4√2。偶数步让新正方形
的边中点接触旧正方形的顶点，中心距为 2√2 + 2，新正方形相对旧正方形旋转 45 度。
于是第 0、1 代为菱形朝向，第 2、3 代为正放，随后重复。

用正方形的八种对称性约化，保存每个轨道在 x ≥ y ≥ 0 的唯一代表。
初态、四个生长方向的集合和重叠判据均保持此对称性，因此只需展开代表的
四个子位置。检测与历史轨道的碰撞也只需比较代表。事实上，把两点坐标
分别取绝对值再降序排列同时使 L∞ 和 L1 距离在所有符号及排列中最小
（取同号再把大的坐标配对）。这两个距离分别对应轴向和对角线方向的
投影分离判据，包含了两种正方形所有的边法向。边界相触允许。

原点、非零的轴上或对角线上的点、其余点分别代表 1、4、8 个中心。
同一位置只计一次，同代不同位置可重叠。过滤时检查所有严格较早的代。
-/

namespace OMA.S_oeis_a261958_c2

open PowerSeries

abbrev R := Zsqrtd (↑(2 : ℕ))
abbrev P := R × R

local instance twoNS : Zsqrtd.Nonsquare 2 :=
  ⟨by
    intro n h
    have : n ≤ 1 := by nlinarith
    interval_cases n <;> contradiction⟩

def foldPoint (p : P) : P :=
  (max |p.1| |p.2|, min |p.1| |p.2|)

def weight (p : P) : ℕ :=
  if p = 0 then 1 else if p.2 = 0 ∨ p.1 = p.2 then 4 else 8

/-- 从上一代中心到本代中心的全部可能位移。 -/
def steps (n : ℕ) : List P :=
  let d : R := match n % 4 with
    | 1 => ⟨0, 4⟩
    | 2 => ⟨2, 2⟩
    | 3 => ⟨4, 0⟩
    | _ => ⟨2, 1⟩
  if n % 4 = 1 ∨ n % 4 = 2 then [(d, 0), (0, d), (-d, 0), (0, -d)]
  else [(d, d), (-d, d), (-d, -d), (d, -d)]

/-- 前四个投影为 x、y、x+y、x-y，后四个取反。 -/
def proj (k : ℕ) (p : P) : R :=
  let t := match k % 4 with
    | 0 => p.1
    | 1 => p.2
    | 2 => p.1 + p.2
    | _ => p.1 - p.2
  if k < 4 then t else -t

def radius (k n : ℕ) : R :=
  if n % 4 < 2 then ⟨0, 2⟩ else if k % 4 < 2 then ⟨2, 0⟩ else ⟨4, 0⟩

def apart (n m : ℕ) (z : P) : Bool :=
  (List.range 8).any fun k => decide (radius k n + radius k m ≤ proj k z)

noncomputable def layer : ℕ → Finset P
  | 0 => {0}
  | n + 1 => by
    classical
    exact ((layer n).biUnion fun q =>
      (steps (n+1)).toFinset.image fun d => foldPoint (q+d)).filter
        fun p => ∀ m : Fin (n+1), ∀ q ∈ layer m.val, apart (n+1) m.val (p-q) = true
termination_by n => n

noncomputable def a (n : ℕ) : ℕ := ∑ p ∈ layer n, weight p

theorem main :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 + 12 * X ^ 4 +
        12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1) := by sorry

end OMA.S_oeis_a261958_c2
