import OMAReductions.R_oeis_a225040_R1

-- Source: https://oeis.org/A225040
-- Credit: @thatoneguy006
-- The only even prime lies below the cutoff. H2 covers the odd primes.
theorem OMA.solution : OMA.R_oeis_a225040_R1.H1 := by
  intro p even hp lower
  have h := hp.eq_two_or_odd
  omega
