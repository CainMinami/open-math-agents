import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1_H2_R1

-- Step WieferichPrime.infinite_isWieferichPrimeBase.R3.H2.R1.H2.R1.H1
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The hypotheses a % 2 = 0 and a % 2 ≠ 0 contradict each other, so the statement holds vacuously.

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1_H2_R1.H1 := by
  intro a h0 h1 _
  exact absurd h0 h1
