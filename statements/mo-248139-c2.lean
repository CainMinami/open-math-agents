-- corrects: mo-248139
import Mathlib

/-!
# Passare 的 amoeba 与偶数点的 ζ 值

https://mathoverflow.net/questions/248139

在直线 1 + z + w = 0 的 amoeba 中取负象限，以 x = -log |z|、y = -log |w|
作坐标。对截面的长度取归一化的 (2n - 2) 阶矩，n = 1 时即为 Passare 的面积。
固定 z 的辐角还给出一族有符号的深度，其矩由 Bernoulli 多项式给出。
在 t = 0 时深度达到截面的上端点，故取 -log (1 - exp (-x))，补上原帖漏掉的负号。
-/

namespace OMA.S_mo_248139_c2

open Set MeasureTheory
open scoped Real

def amoeba : Set (ℝ × ℝ) :=
  {p | ∃ z w : ℂ, z ≠ 0 ∧ w ≠ 0 ∧ 1 + z + w = 0 ∧
    Real.log ‖z‖ = p.1 ∧ Real.log ‖w‖ = p.2}

def slice (x : ℝ) : Set ℝ := {y | 0 ≤ y ∧ (-x, -y) ∈ amoeba}

noncomputable def depth (x t : ℝ) : ℝ :=
  -Real.log ‖1 - (Real.exp (-x) : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)‖

noncomputable def moment (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), x ^ (2 * n - 2) * f x) / (Nat.factorial (2 * n - 2) : ℝ)

noncomputable def areaMoment (n : ℕ) : ℝ :=
  moment n (fun x => ∫ _y in slice x, (1 : ℝ))

theorem main :
    (∀ x : ℝ, 0 < x →
      (∀ t : ℝ, (-x, -depth x t) ∈ amoeba) ∧
      slice x = Icc 0 (depth x 0) ∧ depth x 0 = -Real.log (1 - Real.exp (-x))) ∧
    ∀ n : ℕ, 0 < n →
      (∀ t ∈ Icc (0 : ℝ) 1, moment n (fun x => depth x t) =
        (-1 : ℝ) ^ (n + 1) * (2 * π) ^ (2 * n) / 2 / (Nat.factorial (2 * n) : ℝ) *
          bernoulliFun (2 * n) t) ∧
      HasSum (fun k : ℕ => 1 / (k : ℝ) ^ (2 * n)) (areaMoment n) ∧
      areaMoment n = (-1 : ℝ) ^ (n + 1) * (2 * π) ^ (2 * n) / 2 /
        (Nat.factorial (2 * n) : ℝ) * (bernoulli (2 * n) : ℝ) := by
  sorry

end OMA.S_mo_248139_c2
