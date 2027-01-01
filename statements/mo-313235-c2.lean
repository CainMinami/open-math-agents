-- corrects: mo-313235
import Mathlib

/-!
# 闭极小子流形切除小球后的 Morse 指数

https://mathoverflow.net/questions/313235

给出一个充分条件，适用于圆球中的任意余维，包含二维情形。
用环境光滑向量场扰动嵌入后径向投回单位球面。面积用 Hausdorff 测度计算，
极小性用面积驻定表达，Jacobi 型由面积二阶导数确定。切向和径向的冗余
参数不增加负定子空间的维数。Dirichlet 指数取支撑避开所切闭球的变分。
假设二阶变分满足一阶积分估计。小球的面积上界由嵌入和维数推出。
在二维，证明通过多尺度平均克服单次截断能量未必趋零的困难。
-/

namespace OMA.S_mo_313235_c2

open MeasureTheory Metric Filter Topology
open scoped ContDiff Manifold

noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def fields (d : ℕ) : Submodule ℝ (E d → E d) where
  carrier := {u | ContDiff ℝ ∞ u}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E d => (0 : E d))
    exact contDiff_const
  add_mem' := by
    intro u v hu hv
    change ContDiff ℝ ∞ u at hu
    change ContDiff ℝ ∞ v at hv
    exact hu.add hv
  smul_mem' := by
    intro a u hu
    change ContDiff ℝ ∞ u at hu
    exact (contDiff_const (c := a)).smul hu

abbrev V (d : ℕ) := ↥(fields d)
abbrev Jacobi (d : ℕ) := V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ

variable {d : ℕ} {M : Type}

def area (n : ℕ) (e : M → E d) (u : V d) (t : ℝ) : ℝ :=
  (μH[(n : ℝ)] (Set.range fun x : M =>
    let y := e x + t • u.val (e x)
    ‖y‖⁻¹ • y)).toReal

def Stationary (n : ℕ) (e : M → E d) (Q : Jacobi d) : Prop :=
  (∀ u v, Q u v = Q v u) ∧
  ∀ u : V d, HasDerivAt (area n e u) 0 0 ∧ HasDerivAt (deriv (area n e u)) (Q u u) 0

/-- 环境变分场的一阶大小。 -/
def jetSize (u : V d) (x : E d) : ℝ := ‖u.val x‖ + ‖fderiv ℝ u.val x‖

/-- Jacobi 型的一阶积分估计，与切球中心、半径和指数均无关。 -/
def FirstOrderBound (n : ℕ) (e : M → E d) (Q : Jacobi d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u v : V d,
    |Q u v| ≤ C * ∫ x in Set.range e, jetSize u x * jetSize v x ∂μH[(n : ℝ)]

/-- 齐次性允许在系数单位球面上检验面积二阶变分的负定性。 -/
def HasNegativeSpace [MetricSpace M] (n : ℕ) (e : M → E d)
    (removed : Set M) (k : ℕ) : Prop :=
  ∃ F : Fin k → V d,
    (∀ a ∈ sphere (0 : Fin k → ℝ) 1,
      deriv (deriv (area n e (∑ i, a i • F i))) 0 < 0) ∧
    ∀ i, ∀ x ∈ removed, ∀ᶠ y in 𝓝 x, (F i).val (e y) = 0

def MorseIndex [MetricSpace M] (n : ℕ) (e : M → E d)
    (removed : Set M) (k : ℕ) : Prop :=
  HasNegativeSpace n e removed k ∧ ∀ l, HasNegativeSpace n e removed l → l ≤ k

/-- M 的距离可取诱导的内蕴距离，结论对任意相容距离成立，且半径上界与球心无关。 -/
theorem main : ∀ (n d : ℕ), 2 ≤ n → n + 2 ≤ d →
    ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ChartedSpace (E n) M]
      [IsManifold 𝓘(ℝ, E n) ∞ M] (e : M → E d),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E n) 𝓘(ℝ, E d) ∞ e →
    (∀ x, ‖e x‖ = 1) →
    ∀ (Q : Jacobi d), Stationary n e Q →
    FirstOrderBound n e Q → ∀ (k : ℕ), MorseIndex n e ∅ k →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (p : M) (r : ℝ), 0 < r → r < ρ →
      MorseIndex n e (closedBall p r) k := by sorry

end

end OMA.S_mo_313235_c2
