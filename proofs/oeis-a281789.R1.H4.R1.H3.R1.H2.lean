import OMAReductions.R_oeis_a281789_R1_H4_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a281789_R1_H4_R1_H3_R1.H2 := by
  intro v s hs hr
  obtain ⟨t, ht⟩ := hs
  let h : ℤ := ((s:ℤ)-300*(v:ℤ)^2-1)/6
  have hw : (s:ℤ) = 300*(v:ℤ)^2+1+6*h := by
    have e : (s:ℤ) % 6 = 1 := by exact_mod_cast hr
    unfold h
    omega
  refine ⟨h, hw, ?_⟩
  have ht' : (300*(v:ℤ)^2)^3+1=(s:ℤ)*t := by exact_mod_cast ht
  let q : ℤ := h*(h-5*v)*(h+5*v)
  have hq : (s:ℤ) ∣ 216*q := by
    refine ⟨(6*h+1)^2-(6*h+1)*(300*(v:ℤ)^2)+(300*(v:ℤ)^2)^2-t-18*h, ?_⟩
    unfold q
    linear_combination -ht' - ((6*h+1)^2-(6*h+1)*(300*(v:ℤ)^2)+(300*(v:ℤ)^2)^2-18*h)*hw
  have h216 : (s:ℤ) ∣ (s:ℤ)*t*q - (216*q)*(50*(v:ℤ)^2)^3 :=
    dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hq _)
  rw [show (s:ℤ)*t*q - (216*q)*(50*(v:ℤ)^2)^3 = q by linear_combination -q*ht'] at h216
  exact h216
