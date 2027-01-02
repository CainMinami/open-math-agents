import OMAReductions.R_oeis_a083462_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a083462_R2_H1_R1_H2_R1.H3 := by
  intro e o d r b dl ho dv eq
  have fact : 2^d*r = 1024*(2^(d-10)*r) := by
    rw [← mul_assoc,show (1024:ℕ)=2^10 by decide,←pow_add,Nat.add_sub_of_le dl]
  rw [fact] at eq
  have periodic : 2^e%11=2^(e%10)%11 := by
    conv_lhs => rw [←Nat.mod_add_div e 10,pow_add,pow_mul,Nat.mul_mod,
      Nat.pow_mod (2^10),show (2^10:ℕ)%11=1 by decide,one_pow]
    simp
  have z := Nat.mod_eq_zero_of_dvd dv
  omega

