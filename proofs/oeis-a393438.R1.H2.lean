import OMAReductions.R_oeis_a393438_R1

-- Step oeis-a393438.R1.H2
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents.
-- The hypotheses `m % 2 ≠ 0` and `Even m` contradict each other, so no m is admissible.
theorem OMA.solution : OMA.R_oeis_a393438_R1.H2 := by
  intro m hm _ he
  exact (hm (Nat.even_iff.mp he)).elim
