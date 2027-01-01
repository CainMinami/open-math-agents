import OMAReductions.R_oeis_a376055_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H2
  intro add D B hd hb step p hp v w gain loss n
  rw [Nat.sub_le_iff_le_add]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : v n + gain n ≤ v (n+1) + loss n := by
      unfold v
      rw [step]
      exact add p _ _ hp (hd n) (hb n)
    rw [sum_range_succ,sum_range_succ]
    omega

