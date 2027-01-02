import OMAReductions.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n k t g a b
  have pos : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
  have hn : n^k = g^k*a^k := by
    rw [←mul_pow,show g*a=n from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hb : 10^k = g^k*b^k := by
    rw [←mul_pow,show g*b=10 from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [hn,pow_add,hb,mul_assoc,Nat.mul_div_mul_left _ _ (by positivity),
    Nat.mul_mod_mul_left]
  exact ⟨rfl,rfl⟩

