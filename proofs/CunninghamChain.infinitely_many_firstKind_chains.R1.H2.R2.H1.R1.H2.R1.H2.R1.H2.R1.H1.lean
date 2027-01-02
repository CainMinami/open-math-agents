import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Vacuous: the hypotheses L % 2 = 0 and L % 2 ≠ 0 contradict each other.

theorem OMA.solution :
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L h0 h1 _ _
  exact absurd h0 h1
