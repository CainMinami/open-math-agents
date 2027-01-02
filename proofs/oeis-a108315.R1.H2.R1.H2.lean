import OMAReductions.R_oeis_a108315_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a108315_R1_H2_R1.H2 := by
  intro x d hx hd hu hdiv hp
  have hadd : x+d ∣ x^3+d^3 := by
    apply (Nat.dvd_add_left (dvd_mul_right (x+d) (x*d))).mp
    rw [show x^3+d^3+(x+d)*(x*d) = (x+d)*(x^2+d^2) by ring]
    exact dvd_mul_right _ _
  have hh : x+d ∣ x^3+152 := by
    have := Nat.dvd_sub hadd hdiv
    rwa [show x^3+d^3-(d^3-152) = x^3+152 by omega] at this
  have he := (Nat.dvd_prime hp).mp hh
  have := Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 2 ≤ 3)
  omega
