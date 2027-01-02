import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p j pr r L
  have dvd : 3 ∣ p^2+p+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,r]
  have eq : 3*L = p^2+p+1 := Nat.mul_div_cancel' dvd
  constructor
  · have : 0 < p^2+p+1 := by positivity
    omega
  rw [sigma_one_apply_prime_pow pr,eq]
  induction j with
  | zero => norm_num [Finset.sum_range_succ]; ring
  | succ j ih =>
    rw [show 3*(j+1)+2+1 = 3*j+2+1+1+1+1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (f := fun i => p^(3*i)) (j+1)]
    rw [show 3*(j+1) = 3*j+2+1 by omega]
    simp only [pow_succ]
    ring
