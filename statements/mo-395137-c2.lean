-- corrects: mo-395137
import Mathlib

/-!
# 整轴上的对数扩散 Cauchy 问题

原题 https://mathoverflow.net/questions/395137 （GJC20，现行版本）。
原题没有指定无穷远处的通量。取正的逐点解，要求联合连续至初始面，
仅在正时间要求方程中的导数存在。负时间的函数值不参与解的判定或唯一性。
即使初值为光滑严格正的 2 / cosh² x，全局存在与唯一也不能同时成立，
这已经否定了一般的全局适定性。结论不区分不存在和不唯一。

数值部分对 w = log u 使用前向 Euler 时间步与空间中心差分。
从任意 x 出发只访问 x + hℤ 上的点，输出为 exp (grid g h τ n x)。
在有统一正下界且导数有界并满足下述 Lipschitz 条件的时间段上，
给出 CFL 条件下的对数误差界。这里的附加条件仅用于收敛估计。
-/

namespace OMA.S_mo_395137_c2

noncomputable section

open Real

def profile (x : ℝ) : ℝ := 2 / cosh x ^ 2

def w (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := log (u t x)

def curvature (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ → ℝ := deriv (deriv (w u t))

/-- 将时间截到非负半轴来写闭半平面上的相对连续性。 -/
structure Solution (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (fun p : ℝ × ℝ => u (max p.1 0) p.2)
  pos : ∀ t : ℝ, 0 ≤ t → ∀ x, 0 < u t x
  init : u 0 = g
  space : ∀ t : ℝ, 0 < t → Differentiable ℝ (w u t)
  space₂ : ∀ t : ℝ, 0 < t → Differentiable ℝ (deriv (w u t))
  pde : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s => u s x) (curvature u t x) t

def grid (g : ℝ → ℝ) (h τ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => log (g x)
  | n + 1 => fun x =>
    grid g h τ n x + τ * exp (-grid g h τ n x) / h ^ 2 *
      (grid g h τ n (x+h) + grid g h τ n (x-h) - 2 * grid g h τ n x)

/-- 对光滑解的定量估计。B 同时控制扩散系数、空间二阶导数及两个
Lipschitz 常数。时间导数用方程给出的 exp (-w) * curvature 表示。 -/
structure Regular (u : ℝ → ℝ → ℝ) (T B : ℝ) : Prop where
  space : Differentiable ℝ (w u 0)
  space₂ : Differentiable ℝ (deriv (w u 0))
  coeff : ∀ t ∈ Set.Icc 0 T, ∀ x, exp (-w u t x) ≤ B
  bound : ∀ t ∈ Set.Icc 0 T, ∀ x, |curvature u t x| ≤ B
  spatial : ∀ t ∈ Set.Icc 0 T, ∀ x y, |curvature u t x - curvature u t y| ≤ B * |x - y|
  temporal : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x,
    |exp (-w u s x) * curvature u s x - exp (-w u t x) * curvature u t x| ≤ B * |s-t|

theorem main :
    (¬ ∃ u, Solution profile u ∧
      ∀ v, Solution profile v → ∀ t : ℝ, 0 ≤ t → ∀ x, v t x = u t x) ∧
    (∀ (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (T B h τ : ℝ),
      Solution g u → 0 < T → 0 < B → Regular u T B →
      0 < h → 0 < τ → 2 * τ * B ≤ h ^ 2 →
      ∀ n : ℕ, n * τ ≤ T → ∀ x : ℝ,
        exp (-grid g h τ n x) ≤ B ∧
        |grid g h τ n x - w u (n * τ) x| ≤
          exp (B ^ 2 * T) * (n * τ) * (B ^ 2 * h + B * τ)) := by sorry

end

end OMA.S_mo_395137_c2
