-- corrects: oeis-a249852
import Mathlib

/-!
# A249852 的逐顶点正五边形扩张

原题与图示见 https://oeis.org/A249852 和 https://oeis.org/A249852/a249852.pdf 。
按同一作者在 A247619 中给出的扩张规则，每轮把最新一层的各个五边形
绕各自的五个顶点作中心对称。新图形不能与任何旧图形内部相交。
同一轮同时生成，重合的位置只取一次。旧层先前未能加入的邻居始终受阻。

以外接圆半径的两倍为单位，取竖直向下的单位向量及其每次旋转 144 度所得的五个
方向 uᵢ。位置 z 表示中心 ∑ zᵢ uᵢ。每一轮把坐标系反转，使最新一层的
顶点相对于中心为 -uᵢ/2，因此下一轮中心为 uⱼ - z。每轮更新先得到所有允许
的中心，再把已放置图形转换到新坐标系中保留。

project 给出中心在 uᵢ 方向投影的两倍。正五边形的边法向量恰为这五个
方向或其反向，所以分离轴判据只需检查这些方向。
weight d 是 2 cos(144° d)，三种取值依次为 2、-φ、φ-1。新五边形沿每个方向的
投影区间相对于中心为 [-1, φ/2]（同样放大两倍）。旧五边形若与最新层
同向，在新坐标系中区间为 [-φ/2, 1]，否则为 [-1, φ/2]。允许边界接触。
-/

namespace OMA.S_oeis_a249852_c2

open PowerSeries

abbrev Dir := ZMod 5
abbrev Pos := Dir → ℤ

def ray (j : Dir) : Pos := fun i => if i = j then 1 else 0

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def weight (d : Dir) : ℝ :=
  if d = 0 then 2 else if d = 1 ∨ d = -1 then -φ else φ - 1

noncomputable def project (p : Pos) (i : Dir) : ℝ :=
  ∑ j : Dir, (p j : ℝ) * weight (j - i)

/-- v 在新坐标系中，w 在旧坐标系中。same 记录旧图形与旧坐标系最新层是否同向。 -/
def separated (v w : Pos) (same : Bool) : Prop :=
  ∃ i : Dir, (if same then 2 else 1 + φ / 2) ≤ project v i + project w i ∨
    project v i + project w i ≤ -(if same then φ else 1 + φ / 2)

/-- 第一项是最新一层，第二项保留所有已放置的五边形及其朝向。 -/
abbrev Board := Set Pos × Set (Pos × Bool)

def grow (s : Board) : Board :=
  let nextLayer : Set Pos := {v | (∃ p ∈ s.1, ∃ j : Dir, v = ray j - p) ∧
    ∀ w b, (w, b) ∈ s.2 → separated v w b}
  (nextLayer, {t | (t.1 ∈ nextLayer ∧ t.2 = true) ∨ (-t.1, !t.2) ∈ s.2})

def expansion : ℕ → Board
  | 0 => ({0}, {(0, true)})
  | n + 1 => grow (expansion n)

/-- 中心的横坐标除以 sin(36°)，纵坐标沿向下方向放大两倍。
    横坐标的系数来自 sin(72°) / sin(36°) = φ。 -/
noncomputable def center (p : Pos) : ℝ × ℝ :=
  ((p 1 : ℝ) - p (-1) + φ * ((p (-2) : ℝ) - p 2), project p 0)

/-- 每轮在原坐标系中只数竖轴左侧的不同中心。奇数轮的坐标系已经反转。 -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (n + 1),
    {c ∈ center '' (expansion r).1 | (if r % 2 = 0 then c.1 else -c.1) < 0}.ncard

/-- Colin Barker 的递推与普通生成函数，以及 Stefano Spezia 的指数生成函数。 -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) =
      3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -(X * (X ^ 3 + X ^ 2 + X + 2))) ∧
    ((4 : PowerSeries ℚ) * PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) =
      exp ℚ * (1 + 8 * X + 5 * X ^ 2) - cos ℚ - sin ℚ) := by
  sorry

end OMA.S_oeis_a249852_c2
