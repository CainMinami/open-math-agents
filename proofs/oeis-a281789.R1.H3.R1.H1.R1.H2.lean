import OMAReductions.R_oeis_a281789_R1_H3_R1_H1_R1
import Mathlib

open OMA.S_oeis_a281789

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H2 := by
  intro n h d m hd p q
  let B := 8*d^3+1
  have line : m*B+h*(3*n*h*m)=h*(3*d*(3*n^2+h^2)) := by
    unfold B
    linear_combination 3*d*q-m*p
  have db : h ∣ m*B := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right h (3*n*h*m))).mpr
    rw [line]
    exact dvd_mul_right _ _
  have sub : d^3-1+1=d^3 := Nat.sub_add_cancel (one_le_pow₀ (by omega))
  have a : d^3-1+3*d*m^2=3*n*h^2 := by linarith only [p,sub]
  have eq : (d^3-1)*B^2 + 3*d*(m*B)^2 = h^2*(3*n*B^2) := by
    rw [show (d^3-1)*B^2+3*d*(m*B)^2 = (d^3-1+3*d*m^2)*B^2 by ring,a]
    ring
  change h^2 ∣ (d^3-1)*B^2
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db 2) (3*d))).mpr
  rw [eq]
  exact dvd_mul_right _ _
