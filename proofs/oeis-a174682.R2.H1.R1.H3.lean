import OMAReductions.R_oeis_a174682_R2_H1_R1
import Mathlib

open Finset OMA.R_oeis_a174682_R2
open scoped ZMod

theorem OMA.solution : OMA.R_oeis_a174682_R2_H1_R1.H3 := by
  intro N inst U T b
  have h : ∑ x, b x = 0 := by
    simp only [b,sum_sub_distrib,Fintype.sum_ite_mem,sum_const,nsmul_eq_mul]
    ring
  simpa [ZMod.dft_apply, ← Complex.ofReal_sum] using congrArg Complex.ofReal h
