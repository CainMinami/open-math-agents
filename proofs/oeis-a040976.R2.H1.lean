import OMAReductions.R_oeis_a040976_R2

-- Formal reuse only. The author of PR #425726 proved H1 as exactCount.
-- This file registers that existing finite correlation identity.
-- Step oeis-a040976.R2.H1: hypothesis H1 of reduction oeis-a040976.R2
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425726
-- H1 := ∀ N : ℕ,     let P := Nat.primesLE N     let S := fun j : ZMod (4*N+1) => ∑ p ∈ P, stdAddChar ((p : ZMod (4*N+1))*j)     (∑ j : ZMod (4*N+1), Complex.normSq (S j) * (stdAddChar (2*j)).re) =       ((4*N+1 : ℕ) : ℝ) * ((P.filter fun p => (p-2).Prime).card : ℝ)

theorem OMA.solution : OMA.R_oeis_a040976_R2.H1 := by
  exact OMA.R_oeis_a040976_R2.exactCount
