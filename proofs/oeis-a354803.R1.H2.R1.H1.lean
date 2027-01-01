import OMAReductions.R_oeis_a354803_R1_H2_R1

-- Step oeis-a354803.R1.H2.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- Vacuous case: 3 is prime, so its only prime factor is 3 and the hypothesis
-- 3 ≤ card (primeFactors 3) = 1 fails.

theorem OMA.solution : OMA.R_oeis_a354803_R1_H2_R1.H1 := by
  intro m hm h3
  subst h3
  rw [Nat.Prime.primeFactors Nat.prime_three] at hm
  simp at hm
