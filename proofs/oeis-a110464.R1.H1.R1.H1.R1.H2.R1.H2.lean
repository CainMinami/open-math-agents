import OMAReductions.R_oeis_a110464_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a110464.R1.H1.R1.H1.R1.H2.R1.H2
-- Split submitted through the site (author not listed). Proof written by Claude Code (Claude Opus) agents.
-- Vacuous case: the hypotheses 300 < p and p ≤ 300 contradict each other.

theorem OMA.solution : OMA.R_oeis_a110464_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro p q h1 h2
  exfalso
  omega
