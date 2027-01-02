import OMAReductions.R_oeis_a307087_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a307087 Filter Finset

theorem OMA.solution : OMA.R_oeis_a307087_R1_H2_R1_H1_R1.H2 := by
  intro v d hv he m
  induction m with
  | zero => simp
  | succ m ih =>
    have hn : 1+d m ≠ 0 := by
      intro h
      have ht := he m
      rw [h,mul_zero] at ht
      exact (hv _).ne' ht
    rw [he m,Real.log_mul (hv m).ne' hn,ih,sum_range_succ,add_assoc]
