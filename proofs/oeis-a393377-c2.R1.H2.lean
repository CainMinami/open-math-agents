import OMAReductions.R_oeis_a393377_c2_R1

-- Step oeis-a393377-c2.R1.H2
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents.
-- The hypothesis `¬ Nonempty (ℤ[X])` is refuted by the polynomial `p` itself, so the step
-- holds vacuously.
theorem OMA.solution : OMA.R_oeis_a393377_c2_R1.H2 := by
  intro p h
  exact (h ⟨p⟩).elim
