-- corrects: oeis-a250122
import Mathlib

/-!
OEIS A250122，3.12.12 平面网的配位序列。
蜂窝网由坐标和为 0 或 1 的整数三元组组成，单位坐标步连接相邻点。
s 为 false 时三元组为 (-i,j,i+b-j)，为 true 时对它作
(x,y,z) ↦ (1-x,-y,-z)。两半分别覆盖 x ≤ 0 和 x ≥ 1。
截角后每个顶点是一条带端点的边，p 指定坐标轴。同端点的三个
半边构成三角形，cross 沿指定边到另一端。原点选在 x 轴边上。
-/
namespace OMA.S_oeis_a250122_c2

inductive Axis where
  | x | y | z

structure V where
  s : Bool
  b : Bool
  p : Axis
  i : ℕ
  j : ℤ

def cross (v : V) : V :=
  match v.p, v.b with
  | .x, false => if v.i = 0 then ⟨!v.s, false, .x, 0, -v.j⟩
                 else ⟨v.s, true, .x, v.i - 1, v.j⟩
  | .x, true => ⟨v.s, false, .x, v.i + 1, v.j⟩
  | .y, false => ⟨v.s, true, .y, v.i, v.j + 1⟩
  | .y, true => ⟨v.s, false, .y, v.i, v.j - 1⟩
  | .z, b => ⟨v.s, !b, .z, v.i, v.j⟩

def origin : V := ⟨false, false, .x, 0, 0⟩

def walk : ℕ → V → Prop
  | 0, v => v = origin
  | n+1, v => walk n (cross v) ∨ ∃ q, q ≠ v.p ∧ walk n { v with p := q }

noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {v : V | IsLeast {m | walk m v} n}

/-- 负次数系数补零。 -/
noncomputable def c (n : ℤ) : ℤ := if n < 0 then 0 else a n.toNat

/-- Sloane 的生成函数，按 (1-X)²(1+X²)² 乘开后逐项比较系数。 -/
def generatingFunction : Prop :=
  ∀ n : ℕ, c n - 2*c (n-1) + 3*c (n-2) - 4*c (n-3) + 3*c (n-4) -
    2*c (n-5) + c (n-6) =
    ([1,1,1,3,-1,5,-3,4,-2] : List ℤ).getD n 0

theorem main :
    (∀ k : ℕ, a (4*k) = (if k = 0 then 1 else 10*k - 2) ∧
      a (4*k+1) = 9*k+3 ∧ a (4*k+2) = (if k = 0 then 4 else 8*k+6) ∧
      a (4*k+3) = 9*k+6) ∧ generatingFunction := by sorry

end OMA.S_oeis_a250122_c2
