import OMAReductions.R_Erdos383_erdos_383_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos383.erdos_383.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Reduction by @adavidzh. The parity hypotheses k % 2 = 0 and k % 2 ≠ 0 contradict each other.
-- Written by Claude Code (Claude Opus) agents.

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h0 h1
  exact absurd h0 h1
