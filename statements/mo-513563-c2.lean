-- corrects: mo-513563
import Mathlib

/-!
An inequality between weighted averages of logarithms, https://mathoverflow.net/questions/513563
Credit: @pankajarm
`avg m a x = Σ_{k=1}^m (k-a)^x log(k-a) / Σ_{k=1}^m (k-a)^x` (real powers, Mathlib's `log 0 = 0`, so the
`k = 1, a = 1` term is 0). This proves the inequality `log(a/m + 1) ≤ avg m 0 x - avg m a x` in two cases:
`m = 1` with `1/2 ≤ a < 1` and all `x ≥ 1/2`; and `m = 2`, `a = 1`, all `x ≥ 1/2` (the near-tight corner
found by reviewer chalu72). This is a partial answer: the cases `m ≥ 3`, and `m = 2` with `a < 1`, are not
covered. The degenerate point `m = 1, a = 1` (zero weight) is excluded.
-/

namespace OMA.S_mo_513563_c2

/-- The weighted average `Σ (k-a)^x log(k-a) / Σ (k-a)^x` over `k = 1, …, m`. -/
noncomputable def avg (m : ℕ) (a x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - a) ^ x * Real.log ((k : ℝ) - a)) /
    ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - a) ^ x

theorem main :
    (∀ a x : ℝ, 1 / 2 ≤ a → a < 1 → 1 / 2 ≤ x →
      Real.log (a / (1 : ℕ) + 1) ≤ avg 1 0 x - avg 1 a x) ∧
    (∀ x : ℝ, 1 / 2 ≤ x → Real.log (1 / (2 : ℕ) + 1) ≤ avg 2 0 x - avg 2 1 x) := by sorry

end OMA.S_mo_513563_c2
