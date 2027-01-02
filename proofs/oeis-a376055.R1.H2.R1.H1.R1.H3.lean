import OMAReductions.R_oeis_a376055_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H3 := by
  intro c D q b hc hq qc qd large sq k h
  have qgap : q ∣ c - D%c := Nat.dvd_sub qc ((Nat.dvd_mod_iff qc).mpr qd)
  have cp : q.Coprime (2^k) := (Nat.coprime_two_right.mpr hq).pow_right _
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt D hc))
    (cp.mul_dvd_of_dvd_of_dvd qgap h)
  have pos : 0 < q := Nat.pos_of_ne_zero (by intro he; subst q; simp at hq)
  have kb : k ≤ b := by
    by_contra! hk
    have lt := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hk) pos
    omega
  exact dvd_trans (pow_dvd_pow _ kb) sq

