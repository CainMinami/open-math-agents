-- corrects: mo-203225
import Mathlib

/-!
# 必须转弯的自避游走的停止分布

Joseph O'Rourke, https://mathoverflow.net/questions/203225

取逐步均匀的生长模型。由旋转对称性固定第一步向东。每步只允许向左或向右，
若只有一个合法方向则必选它。允许首次回到原点，此时形成简单多边形并立即停止。
没有合法方向则陷死。长度为已走的单位边数，包含第一步和可能的闭合边。

给出两种结局的无穷时域概率及陷死条件下长度分布的收敛计算式。
两步合并后在对角格上走四个方向，保留中间点造成的阻挡、权重及提前停止。
尾界给出截断误差。下中位数用全体有限尺度上的不等式精确刻画。
原帖的约 70% 与 62 是模拟报告，以下不把样本统计当作总体参数。
-/

namespace OMA.S_mo_203225_c2

noncomputable section

abbrev Point := ℤ × ℤ

/-- past 存放除原点和当前点外已走过的点。horizontal 表示下一步的轴。 -/
structure State where
  pos : Point
  horizontal : Bool
  past : Finset Point

def start : State := ⟨(1, 0), false, ∅⟩

def sign (b : Bool) : ℤ := if b then 1 else -1

def hop (h : Bool) (p : Point) (b : Bool) : Point :=
  if h then (p.1 + sign b, p.2) else (p.1, p.2 + sign b)

def target (s : State) (b : Bool) := hop s.horizontal s.pos b

def child (s : State) (b : Bool) : State :=
  ⟨target s b, !s.horizontal, insert s.pos s.past⟩

/-- 两侧皆被挡时支付 d，只有一侧可走时将全部概率给这一侧。 -/
def choose (a : Finset Point) (p q : Point) (d x y : ℝ) : ℝ :=
  if p ∈ a then (if q ∈ a then d else y)
  else if q ∈ a then x else (x + y) / 2

/-- 至多检查 n 个位置。闭合、陷死、尚未判定的收益依次为 c、d、l。 -/
def run (c d l : ℝ) : ℕ → State → ℝ
  | 0, _ => l
  | n+1, s =>
    if s.pos = (0, 0) then c else
      choose s.past (target s true) (target s false) d
        (run c d l n (child s true)) (run c d l n (child s false))

def closedBy (n : ℕ) := run 1 0 0 n start
def stuckBy (n : ℕ) := run 0 1 0 n start

def polygon : ℝ := ⨆ n, closedBy n
def trap : ℝ := ⨆ n, stuckBy n

/-- 对角格的四个相邻点为 (x±1,y±1)。一轮先按中间点分配概率，
再按终点分配条件概率。每轮从奇数步位置出发，奇数截断时多检查一个位置。 -/
def diagonal (c d : ℝ) : ℕ → Point → Finset Point → ℝ
  | 0, _, _ => 0
  | 1, p, a =>
    if p = (0, 0) then c else
      choose a (p.1, p.2+1) (p.1, p.2-1) d 0 0
  | n+2, p, a =>
    if p = (0, 0) then c else
    let row := fun y : ℤ =>
      let m := (p.1, y)
      let e := (p.1+1, y)
      let w := (p.1-1, y)
      let a' := insert p a
      if m = (0, 0) then c else
        choose a' e w d (diagonal c d n e (insert m a')) (diagonal c d n w (insert m a'))
    choose a (p.1, p.2+1) (p.1, p.2-1) d (row (p.2+1)) (row (p.2-1))

def cutoff (k : ℕ) := (24*k+1)^2 + 12*k + 12
def errorBound (k : ℕ) : ℝ := (2047/2048 : ℝ)^k

/-- 闭合概率、陷死概率、联合分布的截断界、条件分布及其下中位数。 -/
theorem main :
    polygon + trap = 1 ∧
    closedBy 12 = 69/256 ∧ stuckBy 12 = 1/256 ∧ stuckBy 14 = 3/256 ∧
    69/256 ≤ polygon ∧ 3/256 ≤ trap ∧
    (∀ n, closedBy n = diagonal 1 0 n (1, 0) ∅ ∧
      stuckBy n = diagonal 0 1 n (1, 0) ∅) ∧
    (∀ k n, cutoff k ≤ n →
      0 < stuckBy n ∧ 0 ≤ polygon - closedBy n ∧ 0 ≤ trap - stuckBy n ∧
      (polygon - closedBy n) + (trap - stuckBy n) ≤ errorBound k ∧
      ∀ t, |stuckBy t / trap - stuckBy (min t n) / stuckBy n| ≤
        (256/3) * errorBound k) ∧
    (∃ m : ℕ, 12 < m ∧ IsLeast {t : ℕ | 1/2 ≤ stuckBy t / trap} m ∧
      ∀ t : ℕ, m ≤ t ↔ ∀ k, diagonal 0 1 (cutoff k) (1, 0) ∅ ≤
        2 * diagonal 0 1 t (1, 0) ∅) := by
  sorry

end

end OMA.S_mo_203225_c2
