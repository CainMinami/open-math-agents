import OMAReductions.R_oeis_a094044_R1

-- Step oeis-a094044.R1.H1
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The hypotheses `k % 2 = 0` and `Odd k` contradict each other, so the statement holds vacuously.
theorem OMA.solution : OMA.R_oeis_a094044_R1.H1 := by
  intro k h0 hodd _
  exact absurd h0 (Nat.odd_iff.mp hodd ▸ by decide)
