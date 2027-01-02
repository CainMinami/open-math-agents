import OMAReductions.R_oeis_a215048_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a215048

theorem OMA.solution : OMA.R_oeis_a215048_R1_H1_R1.H2 := by
  intro n
  unfold a
  apply congrArg Finset.card
  refine filter_congr fun b hb => ?_
  refine (and_iff_right_of_imp ?_).symm
  intro hp
  have h2 := (mem_Icc.mp hb).1
  by_contra ho
  have hb4 : Odd (b^4) := (Nat.not_even_iff_odd.mp ho).pow
  obtain ⟨j,hj⟩ := hb4
  have hbig := Nat.pow_le_pow_left h2 4
  rcases hp.eq_two_or_odd with he|he <;> omega
