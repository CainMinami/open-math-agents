import OMAReductions.R_oeis_a238940_R1_H4_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a238940_R1_H4_R1_H1_R1.H2 := by
  intro z
  have h := Nat.mod_lt z (by decide : 0 < 4)
  interval_cases (z%4) <;> decide +kernel
