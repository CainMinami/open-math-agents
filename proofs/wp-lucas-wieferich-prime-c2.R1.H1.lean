import OMAReductions.R_wp_lucas_wieferich_prime_c2_R1

-- Step wp-lucas-wieferich-prime-c2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_wp_lucas_wieferich_prime_c2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
