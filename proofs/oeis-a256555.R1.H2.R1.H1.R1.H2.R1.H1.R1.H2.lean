import OMAReductions.R_oeis_a256555_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a256555

theorem OMA.solution : OMA.R_oeis_a256555_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro m n p q hm mp sep pp pq low high
  have pos (a : ℕ) (prime : a.Prime) (gt : m < a) : 0 < a%m := by
    by_contra! h
    have d := Nat.dvd_of_mod_eq_zero (show a%m = 0 by omega)
    rcases (Nat.dvd_prime prime).mp d with e|e <;> omega
  have rp := pos p pp mp
  have rq := pos q pq (by omega)
  have up := Nat.mod_lt p (by omega : 0 < m)
  have uq := Nat.mod_lt q (by omega : 0 < m)
  have ep := Nat.mod_add_div p m
  have eq := Nat.mod_add_div q m
  constructor
  · rcases lt_trichotomy (p/m + q/m) n with h|e|h
    · have z := Nat.mul_le_mul_left m (show p/m + q/m + 2 ≤ n+1 by omega)
      rw [mul_add,mul_add,mul_two] at z
      omega
    · exact e
    have z := Nat.mul_le_mul_left m (show n+1 ≤ p/m + q/m by omega)
    rw [mul_add m (p/m)] at z
    omega
  intro same
  rw [same] at ep
  omega

