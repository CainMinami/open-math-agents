import OMAReductions.R_oeis_a228424_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a228424.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Split submitted through the site (author not listed). Proof written by Claude Code (Claude Opus) agents.
-- Vacuous case: the hypotheses 900 < a and a ≤ 600 contradict each other.

theorem OMA.solution : OMA.R_oeis_a228424_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro a b c d h1 h2
  exfalso
  omega
