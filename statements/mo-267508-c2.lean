-- corrects: mo-267508
import Mathlib

namespace OMA.S_mo_267508_c2

/-! https://mathoverflow.net/questions/267508
原帖补充问题要求给出常见方程的例子。采用评论中建议的 Burgers 方程。
这里的主导作用指加入任意小的正黏性可改变同一初值的全局经典可解性。
激波层的宽度随黏性变化，不主张任意方程或任意初值都有这种差异。 -/

noncomputable def layer (ν x : ℝ) : ℝ :=
  (1 - Real.exp (x / ν)) / (1 + Real.exp (x / ν))

/-- 在非负时间上以所有直线方向写出 Burgers 方程。
对 C¹ 解，沿速度 c 的导数为 u_t + c u_x。黏性项使用一维空间二阶导数。 -/
def Burgers (μ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Continuous (fun p : ℝ × ℝ => deriv (u p.1) p.2) ∧
  (∀ t x : ℝ, 0 ≤ t → DifferentiableAt ℝ (u t) x) ∧
  (μ ≠ 0 → ∀ t x : ℝ, 0 ≤ t → DifferentiableAt ℝ (deriv (u t)) x) ∧
  ∀ t x c : ℝ, 0 ≤ t →
    HasDerivAt (fun s => u s (x + c * s))
      ((c - u t (x + c * t)) * deriv (u t) (x + c * t) +
        μ * deriv (deriv (u t)) (x + c * t)) t

theorem main : ∀ ν : ℝ, 0 < ν →
    (ContDiff ℝ ⊤ (layer ν) ∧ Burgers ν (fun _ => layer ν)) ∧
    ¬ ∃ u : ℝ → ℝ → ℝ, u 0 = layer ν ∧ Burgers 0 u := by
  sorry

end OMA.S_mo_267508_c2
