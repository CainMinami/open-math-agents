-- corrects: mo-406523
import Mathlib

/-!
# 三维欧氏空间上膨胀波动方程的晚期衰减

题源 https://mathoverflow.net/questions/406523 ，取原题特别指定的 n = 3、p = 2/3。
选择实值 Schwartz 空间作为空间正则性条件，时间导数也在 Schwartz 拓扑中取。
因此每个正时刻的 Cauchy 数据具有有限的各阶整数 Sobolev 范数，
无需假设任何半范数关于时间一致有界。两条导数等式用速度 v 把原方程写成
一阶系统，结论使用 Lebesgue 测度下的本质上确界。
-/

namespace OMA.S_mo_406523_c2

open MeasureTheory Laplacian
open scoped SchwartzMap

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem main : ∀ φ v : ℝ → 𝓢(Space, ℝ),
    (∀ t : ℝ, 0 < t → HasDerivAt φ (v t) t ∧
      HasDerivAt v (t ^ (-4 / 3 : ℝ) • Δ (φ t) - (2 / t) • v t) t) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      eLpNormEssSup (v t : Space → ℝ) volume ≤
        ENNReal.ofReal (C * t ^ (-4 / 3 : ℝ)) := by sorry

end OMA.S_mo_406523_c2
