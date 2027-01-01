-- corrects: mo-324440
import Mathlib

/-!
MathOverflow 324440, H. A. Helfgott. 按作者的澄清，平方范数在 [-1,1] 上计算。
支撑取通常的闭支撑。它包含于开区间 (-1,1) 等价于存在下述半径 r。
r 仅用于截去密度恒为零的部分。偶性使 Fourier 变换的正弦项为零。
用上确界表示尾部最大值，显式要求分母为正以排除 Lean 的零除约定。
-/
namespace OMA.S_mo_324440_c2

open MeasureTheory Set Filter Topology

def Piecewise (f : ℝ → ℝ) : Prop :=
  (∃ s : Set ℝ, s.Finite ∧ ∀ x ∉ s, ContinuousAt f x) ∧
  ∀ x, (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧ (∃ l, Tendsto f (𝓝[>] x) (𝓝 l))

structure Density (f : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  outside : ∀ x, r ≤ |x| → f x = 0
  piecewise : Piecewise f
  even : ∀ x, f (-x) = f x
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : (∫ x in -r..r, f x) = 1

noncomputable def cdf (f : ℝ → ℝ) (r x : ℝ) := ∫ u in -r..x, f u

noncomputable def energy (f : ℝ → ℝ) (r : ℝ) :=
  ∫ x in (-1 : ℝ)..1, (cdf f r x)^2

noncomputable def fourier (f : ℝ → ℝ) (r t : ℝ) :=
  ∫ x in -r..r, f x * Real.cos (2 * Real.pi * t * x)

noncomputable def tail (f : ℝ → ℝ) (r : ℝ) :=
  (fun t => |fourier f r t|) '' {t | 1 ≤ |t|}

def Admissible (f : ℝ → ℝ) (r : ℝ) : Prop :=
  Density f r ∧ sSup (tail f r) < 1

noncomputable def objective (f : ℝ → ℝ) (r : ℝ) :=
  energy f r / (1 - sSup (tail f r))

theorem main : ¬ ∃ (f : ℝ → ℝ) (r : ℝ), Admissible f r ∧
    ∀ (g : ℝ → ℝ) (s : ℝ), Admissible g s → objective f r ≤ objective g s := by
  sorry

end OMA.S_mo_324440_c2
