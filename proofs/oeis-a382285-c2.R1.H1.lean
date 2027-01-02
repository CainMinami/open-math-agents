import OMAReductions.R_oeis_a382285_c2_R1

-- Source: https://oeis.org/A382285
-- Credit: @thatoneguy006
-- Each of the 45 omitted shifts has a nontrivial divisor of the step
-- smaller than the initial term, hence also smaller than every translate.
theorem OMA.solution : OMA.R_oeis_a382285_c2_R1.H1 := by
  unfold OMA.R_oeis_a382285_c2_R1.H1
  decide +kernel
