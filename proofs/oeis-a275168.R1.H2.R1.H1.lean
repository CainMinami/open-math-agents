import OMAReductions.R_oeis_a275168_R1_H2_R1

-- Step oeis-a275168.R1.H2.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- Base case n = 182843 = 4^3 + 3 * 245^2 + 52^2.

theorem OMA.solution : OMA.R_oeis_a275168_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  exact ⟨4, 245, 52, by norm_num⟩
