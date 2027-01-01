-- corrects: oeis-a084091
import Mathlib

namespace OMA.S_oeis_a084091_c2

open PowerSeries

noncomputable def G : PowerSeries ℂ := X * (1 + X + X ^ 2 : PowerSeries ℂ)⁻¹

/-- expand 将 X 换为 X^(2^k)。当 k > n 时最低次数已超过 n。 -/
noncomputable def a (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), coeff n (expand (2 ^ k) (by positivity) G)

/-- 模 3 的非平凡 Dirichlet 特征。 -/
noncomputable def chi (n : ℕ) : ℂ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- OEIS A084091 中 Stephan 的猜想，含绝对收敛域内的求和结论。 -/
theorem main : ∀ s : ℂ, 1 < s.re →
    LSeriesSummable chi s ∧
    LSeriesHasSum a s (LSeries chi s / (1 - (2 : ℂ) ^ (-s))) := by sorry

end OMA.S_oeis_a084091_c2
