import OMAReductions.R_mo_487670_R1

-- Source: https://mathoverflow.net/questions/487670
-- Credit: @thatoneguy006
-- The even branch is empty. The comparison at odd primes remains in H2.
theorem OMA.solution : OMA.R_mo_487670_R1.H1 := by
  intro p _ even hp ne
  exact (Nat.zero_ne_one (even.symm.trans (hp.eq_two_or_odd.resolve_left ne))).elim
