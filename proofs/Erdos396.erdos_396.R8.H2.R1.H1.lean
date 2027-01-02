import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1
import Mathlib
-- Credit: @s618392
-- Source: adapted from the merged proof of the same statement at Erdos396.erdos_396.R14.H1

open Nat
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R1.H1 := by
  refine ⟨fun p q i hp h2i => ?_, fun p a n hp h =>
    (hp.pow_dvd_iff_le_factorization (centralBinom_ne_zero n)).1 (h.trans (succ_dvd_centralBinom n))⟩
  have : Fact p.Prime := ⟨hp⟩
  have key (m) : (centralBinom m).factorization p + 2 * padicValNat p m ! =
      padicValNat p (2 * m) ! := by
    have h := choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, ← centralBinom_eq_two_mul_choose] at h
    simp only [← factorization_def _ hp]
    rw [← h, Nat.factorization_mul (mul_ne_zero (centralBinom_ne_zero m) (factorial_ne_zero m))
      (factorial_ne_zero m), Nat.factorization_mul (centralBinom_ne_zero m) (factorial_ne_zero m)]
    simp
    ring
  have h1 := key (p * q + i)
  have h2 := key q
  rw [mul_add, mul_left_comm, padicValNat_factorial_mul_add _ h2i,
    padicValNat_factorial_mul_add _ (by omega : i < p), padicValNat_factorial_mul,
    padicValNat_factorial_mul] at h1
  omega
