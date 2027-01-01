import OMAReductions.R_oeis_a366190_R1

-- Step oeis-a366190.R1.H2
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The hypotheses `n % 2 ≠ 0` and `Even n` contradict each other, so no n is admissible.
theorem OMA.solution : OMA.R_oeis_a366190_R1.H2 := by
  intro n odd _ even
  exact (odd (Nat.even_iff.1 even)).elim
