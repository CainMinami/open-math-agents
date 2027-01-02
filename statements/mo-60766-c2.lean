-- corrects: mo-60766
import Mathlib

/-!
MathOverflow 60766 的单根均匀带电线段特例。取三维 Coulomb 场在平面上的限制，
正线密度 q 吸收物理常数。场采用有限直线段的闭式表达，来自势
q log ((L + R + 2a) / (L + R - 2a)) 的负梯度，仅在线段外使用。
以左右焦距差的一半 b 标记共焦双曲线，c 的符号选择出发侧。
参数 t 是双曲角的 sinh。弧长由欧氏速度积分给出，反向追踪即递减 t。
-/
namespace OMA.S_mo_60766_c2
noncomputable section

def distTo (z x y : ℝ) := Real.sqrt ((x-z)^2 + y^2)

def field (a q x y : ℝ) : ℝ × ℝ :=
  let L := distTo (-a) x y
  let R := distTo a x y
  let k := 4*a*q / ((L+R)^2 - 4*a^2)
  (k*((x+a)/L + (x-a)/R), k*(y/L + y/R))

def U (t : ℝ) := Real.sqrt (1+t^2)
def path (b c t : ℝ) : ℝ × ℝ := (b*U t, c*t)
def velocity (b c t : ℝ) : ℝ × ℝ := (b*t/U t, c)
def speed (b c t : ℝ) := Real.sqrt ((velocity b c t).1^2 + (velocity b c t).2^2)
def arc (b c t : ℝ) := ∫ u in (0:ℝ)..t, speed b c u
def foot (a x y : ℝ) := (distTo (-a) x y - distTo a x y)/2
def outside (a x y : ℝ) := y ≠ 0 ∨ a < |x|

theorem main : ∀ a q : ℝ, 0 < a → 0 < q →
  (∀ x y : ℝ, outside a x y →
    ∃ b c t : ℝ, b = foot a x y ∧ |b| ≤ a ∧ b^2+c^2 = a^2 ∧
      0 < t ∧ path b c t = (x,y) ∧ 0 < arc b c t) ∧
  (∀ b : ℝ, |b| ≤ a → ∃ c : ℝ, 0 ≤ c ∧ b^2+c^2 = a^2) ∧
  (∀ b c : ℝ, b^2+c^2 = a^2 →
    path b c 0 = (b,0) ∧ arc b c 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (path b c) (velocity b c t) t ∧
      HasDerivAt (arc b c) (speed b c t) t) ∧
    (∀ t : ℝ, 0 < t →
      outside a (path b c t).1 (path b c t).2 ∧
      foot a (path b c t).1 (path b c t).2 = b ∧
      ∃ k : ℝ, 0 < k ∧ field a q (path b c t).1 (path b c t).2 = k • velocity b c t) ∧
    StrictMonoOn (arc b c) (Set.Ici 0) ∧
    ∀ s : ℝ, 0 ≤ s → ∃! t : ℝ, 0 ≤ t ∧ arc b c t = s) := by sorry

end
end OMA.S_mo_60766_c2
