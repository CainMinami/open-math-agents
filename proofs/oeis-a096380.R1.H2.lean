import OMAReductions.R_oeis_a096380_R1

-- Step oeis-a096380.R1.H2
-- Credit: @thatoneguy006 (step registration)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/430850
-- The complete Lean proof h2_holds is due to austinfm in the parent reduction.
-- It adapts the sieve of Banks, Freiberg and Turnage-Butterbaugh,
-- Consecutive primes in tuples, section 2, https://arxiv.org/abs/1311.7003.
-- Each excluded shift t gets its own large prime dividing both Q and a + t.
-- Thus even for n = 1 the multiple Q*n + a + t exceeds that prime.

theorem OMA.solution : OMA.R_oeis_a096380_R1.H2 := by
  exact OMA.R_oeis_a096380_R1.h2_holds
