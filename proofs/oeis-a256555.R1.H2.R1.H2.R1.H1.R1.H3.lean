import OMAReductions.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a256555

theorem OMA.solution : OMA.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro m p q hm h
  have hh : (p + m) / m ≤ q / m := Nat.div_le_div_right h
  rw [Nat.add_div_right _ hm] at hh
  exact hh
