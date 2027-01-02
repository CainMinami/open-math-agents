-- corrects: mo-368321
import Mathlib

namespace OMA.S_mo_368321_c2

open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- 光滑边界的局部定义函数刻画。每个边界点附近，区域是一个光滑函数的
严格负下水平集，且该点至少有一个偏导数非零。 -/
def SmoothBoundary (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ frontier U, ∃ (V : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ),
    IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ ρ V ∧ ρ p = 0 ∧
    (deriv (fun x => ρ (x, p.2)) p.1 ≠ 0 ∨ deriv (fun y => ρ (p.1, y)) p.2 ≠ 0) ∧
    ∀ q ∈ V, (q ∈ U ↔ ρ q < 0)

/-- 在整个平面上按分布收敛到 δ(x−y)，其对测试函数的作用是沿对角线以 dy 积分。 -/
def DeltaTrace (φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun t => ∫ p : ℝ × ℝ, φ t p * f p) (𝓝[>] 0) (𝓝 (∫ y : ℝ, f (y, y)))

/-- 在开时间段内光滑，在终时边界点有单侧 C² 正则性。
方程只在 U 内成立，混合偏导条件只在终时刻施加。 -/
def IsSolution (U : Set (ℝ × ℝ)) (T : ℝ) (φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry φ) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ p ∈ U,
    deriv (fun s => φ s p) t =
      deriv (fun x => deriv (fun z => φ t (z, p.2)) x) p.1 +
        (deriv (fun x => φ t (x, p.2)) p.1)^2) ∧
  (∀ p ∈ frontier U,
    ContDiffWithinAt ℝ 2 (Function.uncurry φ) (Iic T ×ˢ univ) (T, p) ∧
    deriv (fun x => deriv (fun y => φ T (x, y)) p.2) p.1 = 0) ∧
  DeltaTrace φ

/-- MathOverflow 368321 所问的唯一性，仅比较时空区域内部的解值。 -/
theorem main : ∀ (U : Set (ℝ × ℝ)) (T : ℝ), IsOpen U → Bornology.IsBounded U →
    SmoothBoundary U → 0 < T → ∀ φ ψ, IsSolution U T φ → IsSolution U T ψ →
    ∀ t ∈ Ioo 0 T, ∀ p ∈ U, φ t p = ψ t p := by
  sorry

end OMA.S_mo_368321_c2
