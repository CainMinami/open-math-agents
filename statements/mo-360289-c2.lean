-- corrects: mo-360289
import Mathlib

/-!
MathOverflow 360289 的迹估计。任取非负参考参数 q，圆盘中心只需计算
一个固定矩阵的幂迹。半径只涉及标量。在常参数情形取 q 为公共值，
半径即为零。对实正迹，中心的实部加减半径给出上下界。
-/
namespace OMA.S_mo_360289_c2

def A (z : ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z + (p.1 : ℂ), -(p.2 : ℂ); 1, 0]

noncomputable def scale (z : ℂ) (q : ℝ × ℝ) : ℝ :=
  max 1 (max ‖z + (q.1 : ℂ)‖ q.2)

def deviation (p q : ℝ × ℝ) : ℝ :=
  max |p.1 - q.1| |p.2 - q.2|

theorem main : ∀ (z : ℂ), z.re ≤ 0 → 0 ≤ z.im →
    ∀ (l : List (ℝ × ℝ)), (∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2) →
    ∀ (q : ℝ × ℝ), 0 ≤ q.1 → 0 ≤ q.2 →
    ‖((l.map (A z)).prod).trace - ((A z q) ^ l.length).trace‖ ≤
      2 * ((l.map fun p => 2 * (scale z q + deviation p q)).prod -
        (2 * scale z q) ^ l.length) := by
  sorry

end OMA.S_mo_360289_c2
