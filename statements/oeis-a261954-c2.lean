-- corrects: oeis-a261954
import Mathlib

/-!
# OEIS A261954，Colin Barker 的递推与生成函数猜想

原题 https://oeis.org/A261954 ，接触方式见 https://oeis.org/A261954/a261954.pdf 。

取内切圆半径为 1。用三个两两成 120° 的单位向量作轴，记录中心在各轴上
投影的两倍，故坐标和为零。初始三角形的三个顶点沿这三条正轴。
奇数步共边反射，中心沿外法向移动 2，朝向翻转。偶数步用新边中点接旧顶点，
沿顶点方向移动 3，朝向不变。沿第一条轴移动 d 对应 (2d,-d,-d)。

可扩展要求新三角形的内部与已有三角形的内部不交。正向三角形相对于中心
由三个坐标均 ≥ -2 刻画，反向则均 ≤ 2。两个同向三角形的中心差须在差体
（各坐标绝对值 ≤ 6）的内部才重叠。异向时，反向中心减正向中心须在
二倍正向三角形的内部，即三个坐标均 > -4。边界接触允许。同代按位置取集合。
-/

namespace OMA.S_oeis_a261954_c2

open PowerSeries

abbrev Point := ℤ × ℤ × ℤ

def up (n : ℕ) : Bool := n % 4 == 0 || n % 4 == 3

def stride (n : ℕ) : ℤ :=
  if up n then (if n % 2 = 1 then 2 else 3) else (if n % 2 = 1 then -2 else -3)

def adjacent (n : ℕ) (q p : Point) : Prop :=
  let d := stride n
  p = q + (2*d, -d, -d) ∨ p = q + (-d, 2*d, -d) ∨ p = q + (-d, -d, 2*d)

def inside (v : Point) : Prop := -4 < v.1 ∧ -4 < v.2.1 ∧ -4 < v.2.2

def overlap (n : ℕ) (p : Point) (m : ℕ) (q : Point) : Prop :=
  let v := p - q
  if up n = up m then |v.1| < 6 ∧ |v.2.1| < 6 ∧ |v.2.2| < 6
  else if up m then inside v else inside (-v)

def generation : ℕ → Set Point
  | 0 => {0}
  | n + 1 => {p | (∃ q ∈ generation n, adjacent (n+1) q p) ∧
      ∀ m : ℕ, m < n+1 → ∀ q ∈ generation m, ¬ overlap (n+1) p m q}
termination_by n => n

noncomputable def a (n : ℕ) : ℕ := (generation n).ncard

theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 6 < n → (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
  sorry

end OMA.S_oeis_a261954_c2
