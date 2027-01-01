import OMAReductions.R_oeis_a106044_R2_H1_R1

-- Step oeis-a106044.R2.H1.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- Base case n = 1: the primes p(1) = 3 and p(2) = 5 satisfy 5 < 3 + 2 * sqrt 3 + 3 = 8.

theorem OMA.solution : OMA.R_oeis_a106044_R2_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  have : Nat.sqrt 3 = 1 := by
    exact (Nat.eq_sqrt.mpr (by norm_num)).symm
  omega
