import OMAReductions.R_oeis_a301510_R1

-- Step oeis-a301510.R1.H1
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- An even prime is 2, which the hypothesis `p ≠ 2` excludes, so the statement holds vacuously.
theorem OMA.solution : OMA.R_oeis_a301510_R1.H1 := by
  intro p h0 hp h2
  exact absurd ((Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr h0)) h2
