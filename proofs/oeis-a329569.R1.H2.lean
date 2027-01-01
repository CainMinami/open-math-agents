import OMAReductions.R_oeis_a329569_R1

-- Source: https://oeis.org/A329569
-- Credit: @thatoneguy006
-- The earliest sequence is valid, so its entries are distinct.
theorem OMA.solution : OMA.R_oeis_a329569_R1.H2 := by
  intro s not_injective earliest
  exact (not_injective earliest.1.1).elim
