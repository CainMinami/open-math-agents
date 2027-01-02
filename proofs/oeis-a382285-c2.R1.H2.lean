import OMAReductions.R_oeis_a382285_c2_R1

-- Source: https://oeis.org/A382285
-- Credit: @thatoneguy006
-- No prime can divide both products. The parent uses the two inputs
-- to witness the local condition for each prime separately.
theorem OMA.solution : OMA.R_oeis_a382285_c2_R1.H2 := by
  unfold OMA.R_oeis_a382285_c2_R1.H2
  decide +kernel
