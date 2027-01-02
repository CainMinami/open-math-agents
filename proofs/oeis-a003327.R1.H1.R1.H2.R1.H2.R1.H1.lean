import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Extract the square of the weighted sum of the displacements. -/

open Nat

theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N m k u v d hm hu
  subst u
  have h : (m+k)*(m^3+k^3+3*(m*(v+d)^2+k*v^2)) =
      (m+k)*(m^3+k^3) + 3*((m*d+(m+k)*v)^2+m*k*d^2) := by ring
  rw [← h]
  exact (mul_right_inj' (by omega : m+k ≠ 0)).symm
