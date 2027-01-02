import OMAReductions.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a256555

theorem OMA.solution : OMA.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro m p q hm hp hq hne
  by_contra! h
  have a := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.1)
  have b := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h.2)
  omega
