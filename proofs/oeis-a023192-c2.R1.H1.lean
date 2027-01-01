import OMAReductions.R_oeis_a023192_c2_R1

-- Credit: @parton69
-- Source: https://oeis.org/A023192 by David W. Wilson.
-- Credit: @Dugongue for the corrected statement, @thatoneguy006 for
-- the reduction https://lefttosolve.com/r/201060 and the root plan in note #3432388.
-- Sean A. Irvine's linked enumerator tests missing residue classes.

theorem OMA.solution : OMA.R_oeis_a023192_c2_R1.H1 := by
  intro q k i hq hk hp hi
  -- Hitting this residue would put the translated prime in the zero class.
  have hz : ((k + i : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_add, hi, add_neg_cancel]
  have hd : q ∣ k + i := (ZMod.natCast_eq_zero_iff (k + i) q).mp hz
  have he : q = k + i := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  exact (ne_of_lt (lt_of_lt_of_le hk (Nat.le_add_right k i))) he
