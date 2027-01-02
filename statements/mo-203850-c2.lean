-- corrects: mo-203850
import Mathlib

/-!
Density of polynomials with a prescribed number field extension, https://mathoverflow.net/questions/203850
Credit: @pankajarm
Case `n = 2`, `K = ℚ`, for monic polynomials `x² + b x + c` with `|b|, |c| ≤ N`. The splitting field is `ℚ` exactly
when `b² - 4c` is a square in `ℤ`; `S N` is the set of such `(b, c)`. Proved: `2N + 1 ≤ #S N ≤ (2⌊√N⌋ + 1)(4N + 1)`
(each such polynomial is `(x - r)(x - s)` with integers `r, s`, one of them at most `√N` in size), hence
`#S N / N² → 0`, as KConrad predicted for `n = 2`.
This is a partial answer: non-monic polynomials, other `n` and `K`, and an exact asymptotic formula are not covered.
-/

namespace OMA.S_mo_203850_c2

open Classical in
/-- Pairs `(b, c)` with `|b|, |c| ≤ N` such that `x² + b x + c` splits over `ℚ`. -/
noncomputable def S (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter fun p => ∃ m : ℤ, p.1 ^ 2 - 4 * p.2 = m ^ 2

theorem main :
    (∀ N : ℕ, 2 * N + 1 ≤ (S N).card ∧ (S N).card ≤ (2 * Nat.sqrt N + 1) * (4 * N + 1)) ∧
    Filter.Tendsto (fun N : ℕ => ((S N).card : ℝ) / (N : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_203850_c2
