-- corrects: mo-436283
import Mathlib

/-!
MathOverflow 436283 询问能否从梁的内力与力矩恢复截面应力。
在正方形截面 [-1,1]² 上，即使纯弯曲的抗弯刚度、挠度、载荷和六个
合力与合矩分量均已给定，也仍然缺少局部 Young 模量的分布信息。
反例允许泊松比为零的各向同性梯度材料，不主张材料给定后仍然不唯一。

Euler–Bernoulli 位移为 (-z w',0,w)，唯一可能非零的应变为 εxx = -z w''。
采用 Hooke 定律 σ = E ε，施加静力平衡、截面应变相容方程
（σxx/E 的 Hessian 为零）及侧面零牵引条件。此时 My = -B w''，
其中 B 为截面积分 ∫ E(y) z² dA，在均质情形下即 EI。
-/
namespace OMA.S_mo_436283_c2
noncomputable section

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ
abbrev Stress := ℝ → ℝ → Tensor

def area (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, f y z

def force (s : Stress) (i : Fin 3) : ℝ := area fun y z => s y z i 0

def moment (s : Stress) (i : Fin 3) : ℝ :=
  area fun y z => ![y * s y z 2 0 - z * s y z 1 0,
    z * s y z 0 0, -y * s y z 0 0] i

def yy (f : ℝ → ℝ → ℝ) (y z : ℝ) := deriv (fun u => deriv (fun v => f v z) u) y
def yz (f : ℝ → ℝ → ℝ) (y z : ℝ) := deriv (fun u => deriv (f u) z) y
def zz (f : ℝ → ℝ → ℝ) (y z : ℝ) := deriv (deriv (f y)) z

def Beam (B : ℝ) (w q E : ℝ → ℝ) (s : Stress) : Prop :=
  ContDiff ℝ 4 w ∧ ContDiff ℝ 2 E ∧
  (∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 < E y) ∧
  B = area (fun y z => E y * z ^ 2) ∧
  (∀ x, deriv (deriv (fun u => B * deriv (deriv w) u)) x = q x) ∧
  (∀ x y z, s y z = !![-E y * z * deriv (deriv w) x, 0, 0; 0, 0, 0; 0, 0, 0]) ∧
  (∀ y z i, deriv (fun u => s u z i 1) y + deriv (fun v => s y v i 2) z = 0) ∧
  (∀ y z : ℝ, |y| ≤ 1 → |z| ≤ 1 →
    (|y| = 1 → ∀ i, s y z i 1 = 0) ∧ (|z| = 1 → ∀ i, s y z i 2 = 0)) ∧
  (let e := fun y z => s y z 0 0 / E y
   ∀ y z : ℝ, |y| < 1 → |z| < 1 → yy e y z = 0 ∧ yz e y z = 0 ∧ zz e y z = 0)

/- 在零泊松比下，互补能密度为平方和除以两倍的局部弹性模量。 -/
def energy (E : ℝ → ℝ) (s : Stress) (y z : ℝ) : ℝ :=
  (∑ i, ∑ j, (s y z i j) ^ 2) / (2 * E y)

def minimizes (E : ℝ → ℝ) (s : Stress) : Prop :=
  ∀ t : Stress, (∀ i j, Continuous (fun p : ℝ × ℝ => t p.1 p.2 i j)) →
    force t = force s → moment t = moment s →
    area (energy E s) ≤ area (energy E t)

theorem main : ∃ (B : ℝ) (w q E₁ E₂ : ℝ → ℝ) (s t : Stress),
    0 < B ∧ Beam B w q E₁ s ∧ Beam B w q E₂ t ∧
    minimizes E₁ s ∧ minimizes E₂ t ∧
    force s = force t ∧ moment s = moment t ∧ moment s 1 ≠ 0 ∧
    ∃ y z : ℝ, |y| < 1 ∧ |z| < 1 ∧ s y z 0 0 ≠ t y z 0 0 := by sorry

end
end OMA.S_mo_436283_c2
