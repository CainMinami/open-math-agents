import OMAReductions.R_oeis_a300356_R1_H2_R1

-- Step oeis-a300356.R1.H2.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- Vacuous case: n = 2 is in the excluded list, contradicting the hypothesis n ∉ list.

theorem OMA.solution : OMA.R_oeis_a300356_R1_H2_R1.H1 := by
  intro n _ _ hn h2
  subst h2
  exact absurd (by decide) hn
