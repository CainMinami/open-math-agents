import OMAReductions.R_oeis_a281789_R1_H3_R1_H2_R1
import Mathlib

open OMA.S_oeis_a281789

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H2_R1.H3 := by
  intro h j b c R hp bp rp eq g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left c bp
  have cp : 0 < c := by
    by_contra! le
    have := show 0 < (h+j)*R by positivity
    rw [show c=0 by omega] at eq
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero] at eq
    omega
  let u := b/g
  let v := c/g
  have bu : b=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)).symm
  have cv : c=g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)).symm
  have up : 0 < u := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq g bu.symm) bp
  have vp : 0 < v := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq g cv.symm) cp
  refine ⟨u,v,up,vp,Nat.coprime_div_gcd_div_gcd gp,bu,cv,?_⟩
  rw [bu,cv] at eq
  have val : h*v^3*g^3=j*u^3*g^3+(h+j)*R := by linear_combination eq
  have lt : j*u^3*g^3 < h*v^3*g^3 := by rw [val]; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨lt_of_mul_lt_mul_right lt (by positivity),?_⟩
  rw [Nat.sub_mul,val,Nat.add_sub_cancel_left]
