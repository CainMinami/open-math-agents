import OMAReductions.R_oeis_a365078_R1_H1_R1

-- Formal reuse only. The author of PR #425802 supplied the full proof as mark.
-- This file registers that theorem for the H1 step.
-- Step oeis-a365078.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a365078.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425802
-- H1 := ∀ n d : ℕ, 1 ≤ n →   let P := primorialFun n   let p := nthPrime n   d < 2*p → d%2 = 1 → d ∣ P → Nat.gcd d (P/d+1) = 1 →   ¬ (P/d+1).Prime →   ∃ r : ℕ, r.Prime ∧ p < r ∧ r^2 ≤ P/d+1 ∧     (if (r - P%r)%2 = 1 then r - P%r else 2*r - P%r) = d

theorem OMA.solution : OMA.R_oeis_a365078_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a365078_R1_H1_R1.mark
