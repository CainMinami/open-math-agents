-- corrects: mo-346150
import Mathlib

/-!
# 允许右端变号的实 Monge–Ampère 方程

原题 https://mathoverflow.net/questions/346150 询问给定区域上的解。
这里取任意维数 n ≥ 2，右端在区域内光滑，允许变号。
要求在整个区域内有 C² 经典解，不要求凸性，也不指定边界值。
函数在区域外的取值任意，开集内的 Hessian 用标准坐标方向计算。
-/

open scoped ContDiff

namespace OMA.S_mo_346150_c2

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ Ω : Set (Fin n → ℝ),
    IsOpen Ω → IsConnected Ω → ∀ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ f Ω →
    ∃ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω,
      (Matrix.of fun i j : Fin n =>
        fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1)).det = f x := by sorry

end OMA.S_mo_346150_c2
