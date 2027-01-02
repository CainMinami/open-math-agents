-- corrects: mo-452713
import Mathlib

/-!
MathOverflow 452713. 对原帖速度估计所对应的时间一致压力估计给出反例。
取 T = 1，区域为三维欧氏单位球，使用笛卡尔坐标和 Lebesgue 测度。
初值为 u(0, ·)，外力允许依赖时间。对所有 1 ≤ p < 3/2，velocitySize
为速度各分量的 p 次、2p 次绝对矩和一阶偏导的 p 次绝对矩之和。
它同时控制初值的 W^{1,p} 范数和原帖所列的两个速度范数。
即使这些量和外力的空间 L¹ 范数在 [0,1] 上一致地任意小，空间
均值为零的压力仍可在某个正时刻具有固定的 L¹ 正下界。
这排除了与原帖同型的时间一致估计，未涉及带时间权重或时间积分的估计。
-/
namespace OMA.S_mo_452713_c2
open MeasureTheory Set
noncomputable section

abbrev X := Fin 3 → ℝ
def rad (x : X) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
def Ω : Set X := {x | rad x < 1}

def D (j : Fin 3) (g : X → ℝ) (x : X) : ℝ :=
  deriv (fun h : ℝ => g (x + h • Pi.single j 1)) 0

def stokes (u : ℝ → X → X) (P : ℝ → X → ℝ) (f : ℝ → X → X) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X, rad x ≤ 1 →
    (∀ i, ContDiffAt ℝ 2 (fun y : ℝ × X => u y.1 y.2 i) (t, x)) ∧
    ContDiffAt ℝ 1 (fun y : ℝ × X => P y.1 y.2) (t, x) ∧
    (∀ i, ContinuousAt (fun y : ℝ × X => f y.1 y.2 i) (t, x))) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X, rad x = 1 → u t x = 0) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω,
    (∑ i, D i (fun y => u t y i) x) = 0 ∧
    ∀ i, deriv (fun s => u s x i) t + D i (P t) x =
      (∑ j, D j (D j (fun y => u t y i)) x) + f t x i) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, (∫ x in Ω, P t x) = 0)

def velocitySize (p : ℝ) (v : X → X) : ℝ :=
  ∫ x in Ω, ∑ i, (|v x i| ^ p + |v x i| ^ (2*p) + ∑ j, |D j (fun y => v y i) x| ^ p)

def L1 (v : X → X) : ℝ := ∫ x in Ω, ∑ i, |v x i|

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η →
    ∃ (u : ℝ → X → X) (P : ℝ → X → ℝ) (f : ℝ → X → X),
      stokes u P f ∧
      (∀ t ∈ Icc (0 : ℝ) 1, L1 (f t) < η ∧
        ∀ p ∈ Ico (1 : ℝ) (3/2), velocitySize p (u t) < η) ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, c ≤ ∫ x in Ω, |P t x| := by
  sorry

end
end OMA.S_mo_452713_c2
