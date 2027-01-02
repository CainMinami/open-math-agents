import OMAReductions.R_OeisA191004_conjecture_1_R1_H1_R1

-- Step OeisA191004.conjecture_1.R1.H1.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- Base case n = 6: a 6 = 1 (6 = 3 + 3 with jacobiSym 2 7 = 1), checked by kernel evaluation.

theorem OMA.solution : OMA.R_OeisA191004_conjecture_1_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  decide +kernel
