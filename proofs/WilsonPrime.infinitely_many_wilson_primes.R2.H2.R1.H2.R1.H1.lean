import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R2_H2_R1_H2_R1

-- Step WilsonPrime.infinitely_many_wilson_primes.R2.H2.R1.H2.R1.H1
-- Reduction by @adavidzh. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Vacuous: the hypotheses N % 2 = 0 and N % 2 ≠ 0 contradict each other.

theorem OMA.solution :
    OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2_H2_R1_H2_R1.H1 := by
  intro N h0 h1
  exact absurd h0 h1
