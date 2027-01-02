import OMAReductions.R_arxiv_2511_03861_R3

-- Step arxiv-2511.03861.R3.H2
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Vacuous: Fin 3 is nonempty (it contains 0), contradicting the hypothesis ¬ Nonempty (Fin 3).

theorem OMA.solution :
    OMA.R_arxiv_2511_03861_R3.H2 := by
  intro d hd
  exact (hd ⟨0⟩).elim
