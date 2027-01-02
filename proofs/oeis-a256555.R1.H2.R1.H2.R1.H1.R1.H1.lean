import OMAReductions.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a256555

theorem OMA.solution : OMA.R_oeis_a256555_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m p q n hm hp h
  have h1 := Nat.mod_add_div p m
  have h2 := Nat.mod_add_div q m
  have h3 := Nat.mod_lt p hm
  have h4 := Nat.mod_lt q hm
  rw [mul_add, mul_one] at h
  have ht : m * (p / m + q / m) < m * (n + 1) := by
    rw [mul_add, mul_add, mul_one]
    omega
  have hl : m * n < m * (p / m + q / m + 1) := by
    rw [mul_add, mul_one, mul_add]
    omega
  have := lt_of_mul_lt_mul_left ht (Nat.zero_le _)
  have := lt_of_mul_lt_mul_left hl (Nat.zero_le _)
  omega
