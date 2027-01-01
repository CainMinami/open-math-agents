import OMAReductions.R_oeis_a351579_R1

-- Credit: @charlesbreeze
-- Source: https://oeis.org/A351579 and @thatoneguy006's R1.
-- A composite divisor below the square has a prime factor in the sieve.
theorem OMA.solution : OMA.R_oeis_a351579_R1.H1 := by
  intro B D sieve m lo hi hd
  have hB : B ≠ 0 := by
    rintro rfl
    norm_num at hi
    omega
  by_contra hm
  refine sieve m.minFac (Nat.minFac_prime (by omega)) ?_ ((Nat.minFac_dvd m).trans hd)
  by_contra! big
  exact (not_le.mpr hi) ((Nat.pow_le_pow_left big 2).trans (Nat.minFac_sq_le_self (by omega) hm))
