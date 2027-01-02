import OMAReductions.R_oeis_a099119_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a099119_R1_H2_R1_H2_R1.H1 := by
  intro P Q g x y F z cop px qy eq
  have dv : P*Q ∣ g*x*y := cop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left px y)
    (by rw [mul_right_comm];exact dvd_mul_of_dvd_left qy x)
  apply Nat.dvd_div_of_mul_dvd
  rw [eq]
  exact Nat.mul_dvd_mul_right dv z
