-- corrects: mo-280634
import Mathlib

/-!
# 绕 t = 1 的几何单值映射
https://mathoverflow.net/questions/280634

用 z = x - 1 作为横坐标。原曲线为 y² = z² Q(t,z)，正规化为 v² = Q(t,z)，
二者由 y = zv 联系。沿正向圆周把 z 平面的小盘旋转一周，旋转角在环带内逐渐
减至零。下面给出这一路径在整条奇异曲线上的显式输运。双向连续的逆族保证
它是沿参数路径的平凡化，故时刻 1 的限制给出几何单值映射的一个代表。
-/

namespace OMA.S_mo_280634_c2

noncomputable section

def Q (t z : ℂ) : ℂ :=
  (z + 1) * (z - 1) * (z - 2) * (z - 3) * (z + 1 - t)

def fiber (t : ℂ) (p : ℂ × ℂ) : Prop := p.2 ^ 2 = p.1 ^ 2 * Q t p.1

def halfTurn (s : ℝ) : ℂ := Complex.exp ((s * Real.pi : ℝ) * Complex.I)

def turn (s : ℝ) : ℂ := halfTurn s ^ 2

def loop (r s : ℝ) : ℂ := 1 + turn s * r

def angle (s : ℝ) (z : ℂ) : ℝ := s * min 1 (max 0 (2 - 4 * ‖z‖))

def spin (s : ℝ) (z : ℂ) : ℂ := turn (angle s z) * z

def ratio (u v : ℂ) : ℂ := Complex.sqrt (1 + v) / Complex.sqrt (1 + u)

/-- 对应因子 z + a 的平方根比值。 -/
def fixedFactor (a : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1/2 then ratio (z / a) (spin s z / a) else 1

/-- 从移动因子中分出旋转项后剩下的平方根比值。 -/
def movingFactor (r s : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1/4 then 1 else ratio (-(r : ℂ) / z) (-(turn s * r) / spin s z)

def scale (r s : ℝ) (z : ℂ) : ℂ :=
  fixedFactor 1 s z * fixedFactor (-1) s z * fixedFactor (-2) s z *
  fixedFactor (-3) s z * (halfTurn (angle s z) * movingFactor r s z)

def transport (r s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (spin s p.1, turn (angle s p.1) * scale r s p.1 * p.2)

/-- 输运保持曲线方程。返回映射在内盘交换两张覆盖片，在外部为恒等，
环带上的作用由 transport 给出。正规化坐标的乘子 scale 在节点上也连续，
一周后交换节点上方的两个不同点。 -/
theorem main : ∀ r : ℝ, 0 < r → r < 1/4 →
    loop r 0 = 1 + (r : ℂ) ∧ loop r 1 = 1 + (r : ℂ) ∧
    Continuous (fun q : ℝ × (ℂ × ℂ) => transport r q.1 q.2) ∧
    (∃ back : ℝ → ℂ × ℂ → ℂ × ℂ,
      Continuous (fun q : ℝ × (ℂ × ℂ) => back q.1 q.2) ∧
      ∀ s p, back s (transport r s p) = p ∧ transport r s (back s p) = p) ∧
    (∀ p, transport r 0 p = p) ∧
    (∀ s p, fiber (1 + (r : ℂ)) p ↔ fiber (loop r s) (transport r s p)) ∧
    (∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1/4 → transport r 1 p = (p.1, -p.2)) ∧
    (∀ p : ℂ × ℂ, 1/2 ≤ ‖p.1‖ → transport r 1 p = p) ∧
    Continuous (fun q : ℝ × ℂ => scale r q.1 q.2) ∧
    (∀ s z, scale r s z ^ 2 * Q (1 + (r : ℂ)) z = Q (loop r s) (spin s z)) ∧
    (∃ v : ℂ, v ^ 2 = Q (1 + (r : ℂ)) 0 ∧ v ≠ -v ∧ scale r 1 0 * v = -v) := by sorry

end

end OMA.S_mo_280634_c2
