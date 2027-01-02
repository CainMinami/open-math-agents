import OMAReductions.R_mo_440253_R1

-- Step mo-440253.R1.H2
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents.
-- The given homeomorphism `h` itself witnesses `Nonempty (ball ≃ₜ ball)`,
-- so the hypothesis `¬ Nonempty (ball ≃ₜ ball)` is contradictory.
theorem OMA.solution : OMA.R_mo_440253_R1.H2 := by
  intro h hne
  exact (hne ⟨h⟩).elim
