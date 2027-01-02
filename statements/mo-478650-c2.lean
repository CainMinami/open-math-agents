-- corrects: mo-478650
import Mathlib

/-!
# 半轴高斯积分算子的特征函数基
原题 https://mathoverflow.net/questions/478650 （yhay81）。

在实 Hilbert 空间上给出极限公式。取任意稠密序列 u，对每个实参数 a，
从 u n 中减去它在前 m 个向量 T(u j) - a • u j 张成的空间上的最小二乘拟合。
令 m 趋于无穷，再对所得残差序列作 Gram–Schmidt 并去掉零项。
留下的每一项以 a 为特征值，所有这些项一起构成完备标准正交系。
只需考虑可数个候选值 candidate T u k。若 u k 距某个单位特征向量小于 1/4，
则该候选值恰好等于其特征值。下确界中的截断保证任意中心处都有下界。
-/

noncomputable section
namespace OMA.S_mo_478650_c2

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace

abbrev μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
abbrev H := Lp ℝ 2 μ

def transform (f : H) (x : ℝ) : ℝ :=
  ∫ y, Real.exp (-(x + y)^2 / 2) * f y ∂μ

def candidate (T : H →L[ℝ] H) (u : ℕ → H) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (j : ℕ) (q : ℚ), dist (u j) (u k) < 1 / 4 ∧
    r = max (-‖T‖) ((q : ℝ) + 2 * ‖T (u j) - (q : ℝ) • u j‖)}

abbrev trial (T : H →L[ℝ] H) (u : ℕ → H) (a : ℝ) (m : ℕ) :=
  Submodule.span ℝ (Set.range fun j : Fin m => T (u j) - a • u j)

def approx (T : H →L[ℝ] H) (u : ℕ → H) (a : ℝ) (n m : ℕ) : H :=
  letI : FiniteDimensional ℝ (trial T u a m) := FiniteDimensional.span_of_finite ℝ (finite_range _)
  letI : CompleteSpace (trial T u a m) := FiniteDimensional.complete ℝ _
  u n - (trial T u a m).starProjection (u n)

def residual (T : H →L[ℝ] H) (u : ℕ → H) (a : ℝ) (n : ℕ) : H :=
  limUnder atTop (approx T u a n)

def mode (T : H →L[ℝ] H) (u : ℕ → H) (a : ℝ) : ℕ → H :=
  gramSchmidtNormed ℝ (residual T u a)

abbrev Index (T : H →L[ℝ] H) (u : ℕ → H) :=
  {p : ℝ × ℕ // mode T u p.1 p.2 ≠ 0}

def basisFun (T : H →L[ℝ] H) (u : ℕ → H) (i : Index T u) : H :=
  mode T u i.val.1 i.val.2

theorem main :
    (∃ u : ℕ → H, DenseRange u) ∧
    (∀ (f : H) (x : ℝ), 0 < x →
      Integrable (fun y => Real.exp (-(x + y)^2 / 2) * f y) μ) ∧
    ∃ T : H →L[ℝ] H, (∀ f, ⇑(T f) =ᵐ[μ] transform f) ∧
      ∀ u : ℕ → H, DenseRange u →
        (∀ a n, Tendsto (approx T u a n) atTop (𝓝 (residual T u a n))) ∧
        Orthonormal ℝ (basisFun T u) ∧
        (Submodule.span ℝ (Set.range (basisFun T u))).topologicalClosure = ⊤ ∧
        (∀ i : Index T u, transform (basisFun T u i) =ᵐ[μ]
          fun x => i.val.1 * basisFun T u i x) ∧
        ∀ a : ℝ, (∃ f : H, f ≠ 0 ∧ transform f =ᵐ[μ] fun x => a * f x) ↔
          (∃ k, candidate T u k = a) ∧ (∃ n, mode T u a n ≠ 0) := by sorry

end OMA.S_mo_478650_c2
