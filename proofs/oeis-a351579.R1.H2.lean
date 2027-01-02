import OMAReductions.R_oeis_a351579_R1

-- Credit: @charlesbreeze
-- Source: https://oeis.org/A351579 and @thatoneguy006's R1.
-- The only possible intervening odd prime in the length-four gap is a multiple of three.
theorem OMA.solution : OMA.R_oeis_a351579_R1.H2 := by
  intro p d hp h h' gap
  refine ⟨h', by omega, ?_⟩
  intro c lo hi hc
  have oddp := h.eq_two_or_odd
  have oddc := hc.eq_two_or_odd
  have hd : 3 ∣ c := by omega
  have := (Nat.dvd_prime hc).mp hd
  omega
