import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reciprocity for the prime gap above a square

Modulo any odd prime r below the gap q and at most N,
the integer -q is a nonzero square. The supplement at 2 and
quadratic reciprocity transfer this information to modulus q.
-/

theorem OMA.solution : OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro N q y hq h8 heq r hr hrN hrq
  have hq2 : q ≠ 2 := by omega
  by_cases hr2 : r = 2
  · subst r
    rw [Nat.cast_ofNat, legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by omega), if_pos (by omega)]
  let : Fact r.Prime := ⟨hr⟩
  have hn : (↑(-(q:ℤ)) : ZMod r) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq hr hq.out]
    omega
  have hs : legendreSym r (-(q:ℤ)) = 1 := by
    apply (legendreSym.eq_one_iff r hn).mpr
    refine ⟨(y:ZMod r), ?_⟩
    have hz := (ZMod.natCast_eq_zero_iff N.factorial r).mpr (Nat.dvd_factorial hr.pos hrN)
    rw [← heq, Nat.cast_add, Nat.cast_pow, sq] at hz
    rw [Int.cast_neg, Int.cast_natCast, eq_neg_of_add_eq_zero_left hz]
  rw [← neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hr2,
    ZMod.χ₄_nat_eq_if_mod_four, if_neg (by have := hr.eq_two_or_odd; omega)] at hs
  by_cases h1 : r % 4 = 1
  · rw [if_pos h1, one_mul] at hs
    rw [legendreSym.quadratic_reciprocity_one_mod_four h1 hq2, hs]
  · have h3 : r % 4 = 3 := by have := hr.eq_two_or_odd; omega
    rw [if_neg h1, neg_one_mul] at hs
    rw [legendreSym.quadratic_reciprocity_three_mod_four h3 (show q % 4 = 3 by omega), hs]
