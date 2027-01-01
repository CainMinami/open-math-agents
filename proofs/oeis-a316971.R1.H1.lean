import OMAReductions.R_oeis_a316971_R1

-- Source: https://oeis.org/A316971 (Robert Israel's conjecture, even prime case)
-- Credit: @SultanovIlnur
theorem OMA.solution : OMA.R_oeis_a316971_R1.H1 := by
  intro q heven hp
  have hq : q = 2 := by
    have hlo := hp.1
    by_contra hne
    have hdiv : 2 ∣ q := Nat.dvd_of_mod_eq_zero heven
    rcases hp.2 2 (Finset.mem_range.mpr (by omega)) with h | h
    · omega
    · exact h hdiv
  subst q
  decide +kernel
