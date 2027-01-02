import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a077714

theorem OMA.solution : OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro f y zero two i hit j hj
  induction j, hj using Nat.le_induction with
  | base => simp [hit]
  | succ j hj ih =>
    rw [Function.iterate_succ_apply',ih]
    rcases show (j-i)%2 = 0 ∨ (j-i)%2 = 1 by omega with h|h
    · rw [h,mul_zero,zero]
      omega
    · rw [h,mul_one,two]
      omega
