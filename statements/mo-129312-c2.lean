-- corrects: mo-129312
import Mathlib

namespace OMA.S_mo_129312_c2
open Filter Set
open scoped Topology
noncomputable section

/-! MathOverflow 129312. 用欧氏空间上的线性算子表示实方阵，范数为诱导的矩阵 2-范数。
按原式要求严格正的平衡点。原帖没有指定在无正解时替代平衡方程的二次规划。 -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n

variable {n : ℕ}

def system (lam : ℝ) (A : Op n) : Op n := A + lam • 1

def feasible (lam : ℝ) (w : Vec n) (A : Op n) (r : Vec n) : Prop :=
  ‖A‖ ^ 2 = 1 ∧ system lam A r = w ∧ ∀ i, 0 < r i

def cost (w r : Vec n) : ℝ := inner ℝ r r - inner ℝ w r

/-- 仅在系统可逆时使用此解。 -/
def state (lam : ℝ) (w : Vec n) (A : Op n) : Vec n :=
  Ring.inverse (system lam A) w

def step (A H : Op n) (t : ℝ) : Op n :=
  ‖A + t • H‖⁻¹ • (A + t • H)

/-- 谱范数可能不可微，归一化时使用沿 H 的右导数，即正步长割线斜率的下确界。 -/
def velocity (A H : Op n) : Op n :=
  H - sInf ((fun t : ℝ => (‖A + t • H‖ - 1) / t) '' Ioi 0) • A

def rate (lam : ℝ) (w r : Vec n) (A H : Op n) : ℝ :=
  inner ℝ (w - (2 : ℝ) • r) (Ring.inverse (system lam A) (velocity A H r))

/-- 对每个可行点，奇异系统存在目标值不同的另一正解。
可逆时给出每个归一化试探方向的目标右导数、可行性及下降保证，
并给出约束局部极小值的一阶必要条件。 -/
theorem main :
    ∀ {n : ℕ} (lam : ℝ) (w : Vec n) (A : Op n) (r : Vec n), feasible lam w A r →
    (¬ IsUnit (system lam A) → ∃ s, feasible lam w A s ∧ cost w s ≠ cost w r) ∧
    (IsUnit (system lam A) →
      state lam w A = r ∧ ∀ H : Op n,
      let path := step A H
      let obj := fun t => cost w (state lam w (path t))
      HasDerivWithinAt obj (rate lam w r A H) (Ioi 0) 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (system lam (path t)) ∧
        feasible lam w (path t) (state lam w (path t)) ∧
        (rate lam w r A H < 0 → obj t < cost w r)) ∧
      (IsLocalMinOn (fun B => cost w (state lam w B))
        {B | feasible lam w B (state lam w B)} A → 0 ≤ rate lam w r A H)) := by
  sorry

end
end OMA.S_mo_129312_c2
