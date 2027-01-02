import OMAReductions.R_oeis_a281789_R1_H3_R1_H2_R1
import Mathlib

open OMA.S_oeis_a281789

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H2_R1.H2 := by
  intro h j b c R K g gb gc rel poly
  have db := pow_dvd_pow_of_dvd gb 3
  have dc := pow_dvd_pow_of_dvd gc 3
  have dr : g^3 ∣ (h+j)*R := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right db j)).mpr
    rw [← rel]
    exact dvd_mul_of_dvd_right dc h
  have expr : (h+j)*R*R+(h+j)*K =
      ((h+j)*(3*h*j^2))*b^3+(2+h*j*(2*j+h))*((h+j)*R) := by
    linear_combination (h+j)*poly
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dr R)).mpr
  rw [expr]
  exact dvd_add (dvd_mul_of_dvd_right db _) (dvd_mul_of_dvd_right dr _)
