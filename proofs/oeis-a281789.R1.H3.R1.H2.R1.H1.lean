import OMAReductions.R_oeis_a281789_R1_H3_R1_H2_R1
import Mathlib

open OMA.S_oeis_a281789

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H2_R1.H1 := by
  intro n h j a b c ha sm df R K
  have kr : h*j*j ≤ h^2*j^2*(h^2+h*j+j^2) := by
    by_cases hp : h=0
    · simp [hp]
    have u : h ≤ h^2 := Nat.le_self_pow (by decide) h
    have l : 1 ≤ h^2+h*j+j^2 := by have := one_le_pow₀ (show 1 ≤ h by omega) (n:=2); omega
    calc
      _ = h*j^2 := by ring
      _ ≤ h^2*j^2 := Nat.mul_le_mul_right _ u
      _ ≤ _ := Nat.le_mul_of_pos_right _ l
  have kd : K+h*j*j=1+h*j*h+h^2*j^2*(h^2+h*j+j^2) :=
    Nat.sub_add_cancel (by omega)
  refine ⟨by unfold R; omega,by omega,?_,?_⟩
  · unfold R
    rw [← ha] at sm df ⊢
    rw [show 3*(a+h)+j-h=3*a+2*h+j by omega]
    linear_combination j*sm.symm + h*df.symm
  · unfold R
    rw [← ha] at sm ⊢
    rw [show 3*(a+h)+j-h=3*a+2*h+j by omega]
    linear_combination kd + 3*h*j^2*sm.symm
