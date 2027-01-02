-- corrects: mo-415854
import Mathlib

/-!
# 几何和的反函数在 n 处的 Taylor 级数

原题 https://mathoverflow.net/questions/415854 明确接受收敛半径的上下界。
在复数域中取满足 g(n) = 1 的反函数分支。p 是其 Taylor 展开，p.radius
是该级数的收敛半径。显式写出的各阶导数即原帖记作 g_k 的反演系数。
对收敛圆内的实数 z ≥ 1，级数之和给出原问题唯一的非负实根。
-/

namespace OMA.S_mo_415854_c2

noncomputable def geom (n : ℕ) (w : ℂ) : ℂ := ∑ i ∈ Finset.range n, w ^ i

theorem main : ∀ n : ℕ, 1 < n →
    ∃ (g : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      HasFPowerSeriesOnBall g p (n : ℂ) p.radius ∧
      g n = 1 ∧
      deriv g n = 2 / ((n : ℂ) * (n - 1)) ∧
      (∀ z ∈ Metric.eball (n : ℂ) p.radius, geom n (g z) = z ∧
        HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * ((z - n) ^ k * iteratedDeriv k g n)) (g z)) ∧
      (∀ z : ℝ, 1 ≤ z → (z : ℂ) ∈ Metric.eball (n : ℂ) p.radius →
        ∃ w : ℝ, 0 ≤ w ∧ geom n w = z ∧ g z = w ∧
          ∀ v : ℝ, 0 ≤ v → geom n v = z → v = w) ∧
      (n = 2 → p.radius = ⊤) ∧
      (2 < n → ENNReal.ofReal (((n : ℝ) - 1) / 32) ≤ p.radius ∧
        p.radius ≤ (n : ENNReal)) := by sorry

end OMA.S_mo_415854_c2
