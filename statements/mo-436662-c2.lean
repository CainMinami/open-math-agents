-- corrects: mo-436662
import Mathlib

/-!
# Helms 的 tetra-eta 级数

https://mathoverflow.net/questions/436662

用 Abel 求和回答复参数赋值及虚轴附近零点是否聚集的问题。以 n + 1 为底，
阻尼因子为 r^(n+1)，两个幂均取复主值。所得函数在整个 Re s < 1 上全纯，
因而穿过虚轴进入正实部区域。该半平面内每一点都有去心无零邻域。
在 Re s ≥ 1 时，任意 r > 0 都不能使阻尼后的通项趋于零。
-/

open Filter Topology

namespace OMA.S_mo_436662_c2

noncomputable def abelTerm (s : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (r : ℂ) * (-(r : ℂ)) ^ n * ((n : ℂ) + 1) ^ (((n : ℂ) + 1) ^ s)

theorem main :
    ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T {s | s.re < 1} ∧
      T 0 = 1 / 4 ∧
      (∀ s : ℂ, s.re < 1 →
        (∀ r : ℝ, 0 ≤ r → r < 1 → Summable (abelTerm s r)) ∧
        Tendsto (fun r : ℝ => ∑' n, abelTerm s r n) (𝓝[<] 1) (𝓝 (T s)) ∧
        ∀ᶠ w in 𝓝[≠] s, T w ≠ 0) ∧
      ∀ s : ℂ, 1 ≤ s.re → ∀ r : ℝ, 0 < r → ¬ Tendsto (abelTerm s r) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_436662_c2
