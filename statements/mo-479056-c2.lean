-- corrects: mo-479056
import Mathlib

/-!
# 离散 Fresnel 传播与 Fraunhofer 近似

来源 https://mathoverflow.net/questions/479056 ，提问者 Not a good mathematician。
记 s = λ d > 0，far 为 true 时删去输出二次相位。常数相位来自主平方根。

原题的连续算子作用于整条实线。取长度 L = √(s N) 的居中窗口，在两端使用
同一组 N 个左端点，步长为 L/N。矩阵元素直接取步长乘以核。向量存放场值，
输出在每个网格单元上作常数延拓，窗口外置零。

对连续紧支场，要求观测位置随网格任意移动并趋于任意实点时，重建场趋于该点的
连续传播值。对光滑紧支场还要求整条实线上的平方误差积分趋零，包括窗口外的能量。
最后考虑原题中长度 L 固定、输入和输出共用同一窗口的情形。对每个窗口都存在
一个连续输入，使任意阶酉矩阵的离散平方误差积分都有与阶数无关的正下界。
-/

namespace OMA.S_mo_479056_c2

open Filter MeasureTheory Set
open scoped Topology ContDiff
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def angle (far : Bool) (s x y : ℝ) : ℝ :=
  (if far then 0 else Real.pi * x ^ 2 / s) + Real.pi * (y ^ 2 - 2 * x * y) / s - Real.pi / 4

def kernel (far : Bool) (s x y : ℝ) : ℂ :=
  (Real.sqrt s : ℂ)⁻¹ * phase (angle far s x y)

def pitch (s : ℝ) (N : ℕ) := Real.sqrt s / Real.sqrt N

def point (s : ℝ) (N : ℕ) (i : Fin N) := ((i.val : ℝ) - N / 2) * pitch s N

def cell (s : ℝ) (N : ℕ) (i : Fin N) := Ico (point s N i) (point s N i + pitch s N)

def propagator (far : Bool) (s : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => (pitch s N : ℂ) * kernel far s (point s N i) (point s N j)

def field (far : Bool) (s : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i : Fin N, (cell s N i).indicator
    (fun _ => (propagator far s N).mulVec (fun j => f (point s N j)) i) x

def propagated (far : Bool) (s : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, kernel far s x y * f y

def fixedError (far : Bool) (s a L : ℝ) (f : ℝ → ℂ) (N : ℕ)
    (U : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let p := fun i : Fin N => a + i.val * (L / N)
  (L / N) * ∑ i, ‖U.mulVec (fun j => f (p j)) i -
    (∫ y in a..a + L, kernel far s (p i) y * f y)‖ ^ 2

theorem main :
    ∀ (far : Bool) (s : ℝ), 0 < s →
      (∀ N : ℕ, 0 < N →
        (propagator far s N).conjTranspose * propagator far s N = 1) ∧
      (∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f →
        ∀ (x : ℝ) (z : ℕ → ℝ), Tendsto z atTop (𝓝 x) →
          Tendsto (fun N => field far s f N (z N)) atTop (𝓝 (propagated far s f x))) ∧
      (∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∀ N, Integrable (fun x : ℝ => ‖field far s f N x - propagated far s f x‖ ^ 2)) ∧
        Tendsto (fun N => ∫ x : ℝ, ‖field far s f N x - propagated far s f x‖ ^ 2)
          atTop (𝓝 0)) ∧
      (∀ a L : ℝ, 0 < L → ∃ (f : ℝ → ℂ) (ε : ℝ), Continuous f ∧ 0 < ε ∧
        ∀ N : ℕ, 0 < N → ∀ U : Matrix (Fin N) (Fin N) ℂ, U.conjTranspose * U = 1 →
          ε ≤ fixedError far s a L f N U) := by sorry

end
end OMA.S_mo_479056_c2
