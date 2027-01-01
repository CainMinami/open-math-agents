-- corrects: oeis-a261956
import Mathlib

/-!
# OEIS A261956 的等边三角形生长与 Colin Barker 的两条猜想

原题和图示见 https://oeis.org/A261956 及 https://oeis.org/A261956/a261956.pdf 。
序列由 Kival Ngaokrajang 提出。坐标模型改编自 Lamb-Stephen 的 Apache 2.0 版本
https://gist.github.com/Lamb-Stephen/1957421b5bf5403185c5be14065ae1a8 。
本版直接用实平面内的开三角形定义逐代生长。结论沿用 @marcusbuffett 的公式表述。

在欧氏空间的平面 x+y+z=0 上，D 取向量 (2,-1,-1) 的三种循环排列。
中心 p、朝向 s=±1 的三角形有三个顶点 p+2sD，对边中点分别为 p-sD。
因此奇数代沿 sD 移动 3 倍，使新边中点落在旧顶点上。偶数代沿 sD 移动
-2 倍并翻转朝向，即沿各条旧边反射。所有中心从原点出发，坐标始终为整数。
边界接触允许，内部相交只禁止跨代发生。同代所有三角形朝向相同，故按中心去重。
-/

namespace OMA.S_oeis_a261956_c2

structure P where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def zero : P := ⟨0, 0, 0⟩

def plus (p q : P) : P := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- 初始朝向为正，每次沿边反射才改变朝向。 -/
def pos (n : ℕ) : Bool := n % 4 == 0 || n % 4 == 1

def offsets (t : ℤ) : List P :=
  [⟨2*t, -t, -t⟩, ⟨-t, 2*t, -t⟩, ⟨-t, -t, 2*t⟩]

/-- 从第 n 代到下一代的三种位移。 -/
def moves (n : ℕ) : List P :=
  let s : ℤ := if pos n then 1 else -1
  offsets (if (n+1) % 2 = 1 then 3*s else -2*s)

/-- 用三条边界直线所限定的开半平面表示内部。 -/
def inside (p : P) (s : Bool) (x y z : ℝ) : Prop :=
  x + y + z = 0 ∧
  if s then (p.x:ℝ) - 2 < x ∧ (p.y:ℝ) - 2 < y ∧ (p.z:ℝ) - 2 < z
  else x < (p.x:ℝ) + 2 ∧ y < (p.y:ℝ) + 2 ∧ z < (p.z:ℝ) + 2

def overlaps (p q : P) (s t : Bool) : Prop :=
  ∃ x y z : ℝ, inside p s x y z ∧ inside q t x y z

/-- 第一分量是当代新增中心，第二分量记录此前各代的中心及朝向。
每次只从当代提出候选，同时对照截至当代的全部三角形检查其内部。 -/
def generation : ℕ → Set P × Set (P × Bool)
  | 0 => ({zero}, ∅)
  | n+1 =>
    let (l, h) := generation n
    let prev : Set (P × Bool) := {b | (b.1 ∈ l ∧ b.2 = pos n) ∨ b ∈ h}
    ({p | (∃ q ∈ l, ∃ d ∈ moves n, plus q d = p) ∧
      ¬ ∃ b ∈ prev, overlaps p b.1 (pos (n+1)) b.2}, prev)

noncomputable def a (n : ℕ) : ℤ := (generation n).1.ncard

open PowerSeries

theorem main :
    (PowerSeries.mk a * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      -(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1)) ∧
    (∀ n : ℕ, 13 < n → a n = a (n - 2) + a (n - 8) - a (n - 10)) := by sorry

end OMA.S_oeis_a261956_c2
