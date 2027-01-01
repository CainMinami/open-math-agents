import OMAReductions.R_oeis_a144127_R2

-- Formal reuse only. The author of PR #425623 supplied the full proof as localBound.
-- This file registers that existing H1 result.
-- Step oeis-a144127.R2.H1: hypothesis H1 of reduction oeis-a144127.R2
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425623
-- H1 := ∀ m p : ℕ, m%5 ≠ 2 → p.Prime →     p ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) → 37 ≤ p

theorem OMA.solution : OMA.R_oeis_a144127_R2.H1 := by
  exact OMA.R_oeis_a144127_R2.localBound
