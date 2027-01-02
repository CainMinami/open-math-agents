-- corrects: oeis-a261955
import Mathlib

/-!
# OEIS A261955 的交替正三角形生长与 Barker 的两个猜想

题源 https://oeis.org/A261955 ，Kival Ngaokrajang 的图见
https://oeis.org/A261955/a261955.pdf 。沿用 @ivillar 的生成函数写法。
几何定义改编自 Stephen Lamb 的 Apache-2.0 版本，改用按奇偶直接选取位移的集合规则，
并将生长过程的存在唯一性纳入结论。许可全文见配套证明。
https://gist.github.com/Lamb-Stephen/2e03f36095edbc5cb226dac537b1fd28

在欧氏平面 x+y+z=0 中，令 D 遍取 (2,-1,-1) 的三个循环置换。中心为 p、方向
为 s = ±1 的三角形顶点为 p+2sD，三边等长，对边中点为 p-sD。奇数代沿该边
反射，中心移到 p-2sD，方向取反。偶数代方向保持，中心移到 p-3sD，新顶点落在
原边中点。种子中心和所有位移均为整数坐标，且坐标和为零。

只有上一代提出候选位置。可扩张要求候选与所有旧三角形的开内部不相交，
允许边界接触和同代重叠。每代方向统一，故可用中心的有限集合对重合三角形去重。
-/

namespace OMA.S_oeis_a261955_c2

open PowerSeries

structure P where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def zero : P := ⟨0, 0, 0⟩

def plus (p q : P) : P := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- 初始方向为正，在且仅在奇数代翻转。 -/
def pos (n : ℕ) : Bool := n % 4 == 0 || n % 4 == 3

def offsets (t : ℤ) : List P := [⟨2*t,-t,-t⟩, ⟨-t,2*t,-t⟩, ⟨-t,-t,2*t⟩]

def moves (n : ℕ) : List P :=
  let s : ℤ := if pos n then 1 else -1
  offsets (if (n+1) % 2 = 1 then -2*s else -3*s)

/-- 平面内由三条开半平面界定的正三角形内部。 -/
def inside (p : P) (s : Bool) (x y z : ℝ) : Prop :=
  x+y+z = 0 ∧
  if s then (p.x:ℝ)-2 < x ∧ (p.y:ℝ)-2 < y ∧ (p.z:ℝ)-2 < z
  else x < (p.x:ℝ)+2 ∧ y < (p.y:ℝ)+2 ∧ z < (p.z:ℝ)+2

def overlaps (p q : P) (s t : Bool) : Prop :=
  ∃ x y z : ℝ, inside p s x y z ∧ inside q t x y z

def Rules (f : ℕ → Finset P) : Prop :=
  (∀ p, p ∈ f 0 ↔ p = zero) ∧
  ∀ n p, p ∈ f (n+1) ↔
    (∃ q ∈ f n, ∃ d ∈ moves n, plus q d = p) ∧
    ¬ ∃ m, m ≤ n ∧ ∃ b ∈ f m, overlaps p b (pos (n+1)) (pos m)

def a (f : ℕ → Finset P) (n : ℕ) : ℤ := (f n).card

theorem main :
    (∃! f, Rules f) ∧
    ∀ f, Rules f →
      (∀ n : ℕ, 13 < n → a f n = a f (n - 2) + a f (n - 8) - a f (n - 10)) ∧
      mk (a f) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
        -(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 -
          3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) := by sorry

end OMA.S_oeis_a261955_c2
