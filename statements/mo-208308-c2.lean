-- corrects: mo-208308
import Mathlib

/-!
https://mathoverflow.net/questions/208308/scale-vector-in-scaled-pivoting-numerical-methods

作者追问最佳精度收益能否由重算量控制。这里用相对无穷范数前向误差之差
衡量收益。每次完整扫描剩余方阵，计入最后的单元素行。即使固定为三阶，
三位十进制最近舍入、指数不限、精确比较主元比值，收益也没有有限上界。
“多数”需要指定输入分布，本结论只回答最优收益上界问题。
-/
namespace OMA.S_mo_208308_c2

noncomputable section

def scans (n : ℕ) := ∑ m ∈ Finset.range n, m * m
def comparisons (n : ℕ) := ∑ m ∈ Finset.range n, m * (m - 1)

def decade (u : ℝ) : Prop := ∃ k : ℤ, u = (10 : ℝ) ^ k

/-- 三位十进制舍入。第一项允许精确可表示的结果（含零），
第二项取所在数量级的最近格点，中点允许任一方向。 -/
def Fl (x y : ℝ) : Prop :=
  (x = y ∧ ∃ u : ℝ, decade u ∧ ∃ m : ℤ, |m| ≤ 999 ∧ y = m * u) ∨
  ∃ u : ℝ, decade u ∧ 100*u ≤ |x| ∧ |x| < 1000*u ∧
    (∃ m : ℤ, y = m * u) ∧ |x-y| ≤ u/2

structure Row where
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def Row.input (p : Row) :=
  Fl p.a p.a ∧ Fl p.b p.b ∧ Fl p.c p.c ∧ Fl p.r p.r

def Row.fits (p : Row) (v : Vec) :=
  p.a*v.x + p.b*v.y + p.c*v.z = p.r

def Row.tailScale (p : Row) := max |p.b| |p.c|
def Row.scale (p : Row) := max |p.a| p.tailScale

def subMul (a m b r : ℝ) := ∃ t, Fl (m*b) t ∧ Fl (a-t) r

def reduceRow (p q s : Row) :=
  ∃ m, Fl (q.a / p.a) m ∧ s.a = 0 ∧ subMul q.b m p.b s.b ∧
    subMul q.c m p.c s.c ∧ subMul q.r m p.r s.r

/-- 第二步消元及全部回代。 -/
def finish (p u v : Row) (w : Vec) :=
  u.b ≠ 0 ∧ ∃ m c r h i j, Fl (v.b/u.b) m ∧
    subMul v.c m u.c c ∧ subMul v.r m u.r r ∧ c ≠ 0 ∧
    Fl (r/c) w.z ∧ subMul u.r w.z u.c h ∧ Fl (h/u.b) w.y ∧
    subMul p.r w.z p.c i ∧ subMul i w.y p.b j ∧ Fl (j/p.a) w.x

/-- 按第一步选中行在前排列输入，余行保留原次序，同分取先。
固定法沿用原行尺度，动态法扫描消元后的剩余系数。 -/
def run (dynamic : Bool) (p q s : Row) (w : Vec) :=
  p.a ≠ 0 ∧ 0 < q.scale ∧ 0 < s.scale ∧
  |q.a| / q.scale ≤ |p.a| / p.scale ∧ |s.a| / s.scale ≤ |p.a| / p.scale ∧
  ∃ u v, reduceRow p q u ∧ reduceRow p s v ∧
    0 < u.tailScale ∧ 0 < v.tailScale ∧
    let su := if dynamic then u.tailScale else q.scale
    let sv := if dynamic then v.tailScale else s.scale
    if |v.b| / sv ≤ |u.b| / su then finish p u v w else finish p v u w

def relErr (w t : Vec) :=
  max |w.x-t.x| (max |w.y-t.y| |w.z-t.z|) / max |t.x| (max |t.y| |t.z|)

theorem main :
    (∀ n : ℕ, 6 * scans n + 3*n^2 = 2*n^3 + n ∧
      3 * comparisons n + 3*n^2 = n^3 + 2*n) ∧
    (∀ M : ℝ, 0 < M → ∃ (p q s : Row) (t f d : Vec),
      p.input ∧ q.input ∧ s.input ∧
      (p.fits t ∧ q.fits t ∧ s.fits t) ∧
      (∀ w, p.fits w → q.fits w → s.fits w → w = t) ∧
      max |t.x| (max |t.y| |t.z|) = 1 ∧
      run false p q s f ∧ run true p q s d ∧
      relErr d t ≤ 1/1000 ∧ M < relErr f t - relErr d t) := by sorry

end
end OMA.S_mo_208308_c2
