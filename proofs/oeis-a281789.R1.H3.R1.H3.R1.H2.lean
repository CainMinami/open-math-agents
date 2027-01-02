import OMAReductions.R_oeis_a281789_R1_H3_R1_H3_R1
import Mathlib

open OMA.S_oeis_a281789

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H3_R1.H2 := by
  intro h j b c R K hp bp rp eq poly
  let g := Nat.gcd b c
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
  refine ⟨u,v,g,up,vp,gp,Nat.coprime_div_gcd_div_gcd gp,bu,?_⟩
  intro D M
  rw [bu,cv] at eq
  have val : h*v^3*g^3=j*u^3*g^3+(h+j)*R := by linear_combination eq
  have e : D*g^3=(h+j)*R := by unfold D; rw [Nat.sub_mul,val,Nat.add_sub_cancel_left]
  have dp : 0 < D := by
    have den : 0 < D*g^3 := e.symm ▸ (show 0 < (h+j)*R by positivity)
    by_contra! z
    rw [show D=0 by omega,zero_mul] at den
    exact lt_irrefl _ den
  refine ⟨dp,e,?_⟩
  rw [poly,bu,mul_pow]
  unfold M
  linear_combination 3*h*j^2*u^3*e
