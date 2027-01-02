import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

`p - 1` is a multiple of `2 ^ 16`, which is impossible for `p ≤ 2400`.
-/

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q e t h1 h2 _ _ hq _ hp he ht _ _
  exfalso
  have h5 : 2 ^ 15 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  rw [← he] at h5
  have hq1 : 1 ≤ q := hq.one_lt.le
  have h6 : 2 * e * 1 ≤ 2 * e * q := Nat.mul_le_mul_left _ hq1
  norm_num at h5
  omega
