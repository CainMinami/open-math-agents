-- corrects: mo-419545
import Mathlib

namespace OMA.S_mo_419545_c2

/-!
取复流形 X 为一点，E = ℂ³。拉回丛在 E 上有标准全纯标架。
在 E ∖ {0} 上，恒等映射 v ↦ v 是自然线丛的无零全纯标架。
度量矩阵为 w(v) I₃，其中 w 是光滑正函数。
第一 Chern 形式为 -(i/2π) ∂∂̄ log det h。在复直线 v + ζu 上，
其对 (∂x, ∂y) 的取值为 -Δ log det h / (4π)，ζ = x + iy。
同一点出现相反的严格不等式，故一般不存在任一方向的半正定序关系。
-/

abbrev V := ℂ × ℂ × ℂ

def ambientDet (w : V → ℝ) (v : V) : ℝ := w v ^ 3

def lineDet (w : V → ℝ) (v : V) : ℝ :=
  w v * (Complex.normSq v.1 + Complex.normSq v.2.1 + Complex.normSq v.2.2)

noncomputable def second (f : ℝ → ℝ) : ℝ := deriv (deriv f) 0

noncomputable def cOne (D : V → ℝ) (v u : V) : ℝ :=
  -(second (fun t => Real.log (D (v + (t : ℂ) • u))) +
    second (fun t => Real.log (D (v + ((t : ℂ) * Complex.I) • u)))) /
    (4 * Real.pi)

theorem main :
    ∃ w : V → ℝ, ContDiff ℝ ⊤ w ∧ (∀ v, 0 < w v) ∧
      ∃ v : V, v ≠ 0 ∧ ∃ u z : V,
        cOne (ambientDet w) v u < cOne (lineDet w) v u ∧
        cOne (lineDet w) v z < cOne (ambientDet w) v z := by sorry

end OMA.S_mo_419545_c2
