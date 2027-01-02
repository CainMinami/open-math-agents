-- corrects: oeis-a190788
import Mathlib

/-!
# OEIS A190788 — Mathar 递推式的精确起点

来源 https://oeis.org/A190788 （R. J. Mathar，2013-11-28）
沿用 @ivillar 的形式幂级数表述。S 的常数项选定平方根分支，
G 的系数即 A190788。原齐次递推在首个可用指标 7 处不成立，
左端为 16，从 8 起恒为零。
-/

namespace OMA.S_oeis_a190788_c2

open PowerSeries

theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    G * ((X - 1) * S + X) = (X - 1) * S →
    ∀ n : ℕ, 7 ≤ n →
      (1 - (n : ℚ)) * coeff n G + (-5 + 3 * (n : ℚ)) * coeff (n - 1) G +
        (-14 + 6 * (n : ℚ)) * coeff (n - 2) G + (76 - 24 * (n : ℚ)) * coeff (n - 3) G +
        (-12 + 4 * (n : ℚ)) * coeff (n - 4) G + (-212 + 44 * (n : ℚ)) * coeff (n - 5) G +
        (256 - 48 * (n : ℚ)) * coeff (n - 6) G + (-96 + 16 * (n : ℚ)) * coeff (n - 7) G =
          (if n = 7 then 16 else 0) := by
  sorry

end OMA.S_oeis_a190788_c2
