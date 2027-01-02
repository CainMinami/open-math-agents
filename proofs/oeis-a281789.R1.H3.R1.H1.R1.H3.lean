import OMAReductions.R_oeis_a281789_R1_H3_R1_H1_R1
import Mathlib

open OMA.S_oeis_a281789

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H3 := by
  intro n h d m hd p q A X
  have sub : A+1=d^3 := Nat.sub_add_cancel (one_le_pow₀ (by omega))
  have ex : X=3*h^2*n := by unfold X; linarith only [sub,p]
  have quartic : X^2+3*h^6=3*h^3*m*(m^2+3*d^2) := by
    rw [ex,mul_assoc (3*h^3) m,q]
    ring
  refine ⟨ex,?_,quartic⟩
  have val : A^2+3*h^6 + m*(6*A*d*m+9*d^2*m^3) = m*(3*h^3*(m^2+3*d^2)) := by
    unfold X at quartic
    linear_combination quartic
  apply (Nat.dvd_add_iff_left (dvd_mul_right m (6*A*d*m+9*d^2*m^3))).mpr
  rw [val]
  exact dvd_mul_right _ _
