import OMAReductions.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Uniqueness for large divisors

Equality of the squares modulo q forces equality or a sum of q.
In the second case the smaller argument is at most q/2, which
contradicts the lower bound on its quadratic value.
-/

theorem OMA.solution : OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro q L M hq l lq m mq sl sm dl dm
  let : Fact q.Prime := ⟨hq⟩
  have eqn (a : ℕ) (ha : 2 ≤ a) (hd : q ∣ 2*a^2-1) :
      2*(a : ZMod q)^2 = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (2*a^2-1) q).mpr hd
    rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat, sub_eq_zero] at he
    exact he
  have hn : (2:ZMod q) ≠ 0 := by
    have h : (↑(2:ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two]
      omega
    simpa using h
  have hs := mul_left_cancel₀ hn ((eqn L l dl).trans (eqn M m dm).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · have hh := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt lq, Nat.mod_eq_of_lt mq] using hh
  · have hd : q ∣ L+M := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
    have lt : q < L+M := by
      have s : q^2 ≤ 2*L^2 := by omega
      have t : q^2 ≤ 2*M^2 := by omega
      nlinarith
    obtain ⟨j,hj⟩ := hd
    have hj' : 2 ≤ j := by nlinarith
    nlinarith
