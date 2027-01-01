import OMAReductions.R_mse_1803721_R3_H2_R1

-- Step mse-1803721.R3.H2.R1.H1
-- Split by @thread3d (parent reduction by @bigdegenenergy). Proof written by Claude Code (Claude Opus) agents.
-- Base case n = 4: 4 ^ 2 = 16 does not divide 3 ^ 4 + 2 ^ 4 + 1 = 98.

theorem OMA.solution : OMA.R_mse_1803721_R3_H2_R1.H1 := by
  intro n _ _ h
  subst h
  norm_num
