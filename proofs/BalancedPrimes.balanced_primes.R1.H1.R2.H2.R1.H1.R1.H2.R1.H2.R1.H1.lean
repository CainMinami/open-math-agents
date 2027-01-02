import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step BalancedPrimes.balanced_primes.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1
  intro hh0
  intro hh1
  exfalso
  try clear v0
  try clear v1
  omega
