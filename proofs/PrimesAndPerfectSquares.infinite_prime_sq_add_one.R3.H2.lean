import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R3
import Mathlib

open ArithmeticFunction

private lemma rough_parity (m : ℕ) (hm : 1 < m) (hr : m < m.minFac^3)
    (hc : ¬ m.Prime) : liouville m = 1 := by
  let p := m.minFac
  let q := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hpq : p ≤ q := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [he, ← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hq : q.Prime := by
    by_contra h
    have hq1 := hp.one_lt.trans_le hpq
    have hd : q.minFac ∣ m := he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have hl : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd
    have hsq : p^2 ≤ q :=
      (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) h)
    exact hr.not_ge (calc
      p^3 = p*p^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul_left _ hsq
      _ = m := he)
  rw [← he, liouville_apply_mul, liouville_apply hp.ne_zero, liouville_apply hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]
  norm_num

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R3.H2 := rough_parity
