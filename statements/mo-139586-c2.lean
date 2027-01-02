-- corrects: mo-139586
import Mathlib

/-!
MathOverflow 139586, https://mathoverflow.net/questions/139586

采用 Hirzebruch 在 Singularities of algebraic surfaces 中介绍的 Chebyshev
分离变量构造，给出每个正次数的 A₁ 型例子。二次时调整常数项得到二次锥面。
当 d ≥ 3 时，节点数 N = 3 ⌊d/2⌋² ⌊(d-1)/2⌋。末尾的不等式给出
(27/32)(1 - 1/d) ≤ N/M ≤ 27/32，其中 M = 4d(d-1)²/9 是 Miyaoka
上界的表达式。这里比较数值，不主张构造最优，也不另证一般上界。
-/
namespace OMA.S_mo_139586_c2

noncomputable section
open Polynomial

def P (d : ℕ) : ℂ[X] := Chebyshev.T ℂ d

def binary (d : ℕ) (x w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (d + 1), (P d).coeff i * x ^ i * w ^ (d - i)

/-- 复射影空间中以齐次坐标 [x:y:z:w] 表示的曲面方程为 F = 0。 -/
def F (d : ℕ) (x y z w : ℂ) : ℂ :=
  binary d x w + binary d y w + binary d z w + (if d = 2 then 3 else 1) * w ^ d

/-- 在 w = 1 的仿射图上，此条件刻画全部奇点。
在 w = 0 时，仅用这三个偏导数就足以排除所有无穷远奇点。 -/
def singularSlice (d : ℕ) (x y z w : ℂ) : Prop :=
  F d x y z w = 0 ∧
  deriv (fun t => F d t y z w) x = 0 ∧
  deriv (fun t => F d x t z w) y = 0 ∧
  deriv (fun t => F d x y t w) z = 0

/-- 以 a 为中心、微分可逆的全纯局部坐标。 -/
def coord (a : ℂ) (u : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ u a ∧ u a = 0 ∧ deriv u a ≠ 0

def nodeAt (d : ℕ) (a b c : ℂ) : Prop :=
  ∃ u v s : ℂ → ℂ, coord a u ∧ coord b v ∧ coord c s ∧
    ∀ x y z : ℂ, F d x y z 1 = u x ^ 2 + v y ^ 2 + s z ^ 2

theorem main :
    ∀ d : ℕ, 0 < d →
    (P d).natDegree = d ∧
    (∀ r x y z w : ℂ, F d (r*x) (r*y) (r*z) (r*w) = r^d * F d x y z w) ∧
    (∀ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → ¬ singularSlice d x y z 0) ∧
    ∃ S : Finset (ℂ × ℂ × ℂ),
      (∀ x y z : ℂ, singularSlice d x y z 1 ↔ (x,y,z) ∈ S) ∧
      (∀ a b c : ℂ, (a,b,c) ∈ S → nodeAt d a b c) ∧
      S.card = (if d = 2 then 1 else 3 * (d / 2)^2 * ((d-1) / 2)) ∧
      (3 ≤ d → 32 * S.card ≤ 12*d*(d-1)^2 ∧
        12*d*(d-1)^2 ≤ 32 * S.card + 12*(d-1)^2) := by sorry

end
end OMA.S_mo_139586_c2
