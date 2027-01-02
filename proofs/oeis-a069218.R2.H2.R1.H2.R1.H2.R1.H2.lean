import OMAReductions.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Sum the run potential inequality and bound the terminal loss by five. -/

open OMA.S_oeis_a069218 Finset Filter
open OMA.R_oeis_a069218_R2_H2_R1_H2_R1 (primitive step_eq two_clear)
open OMA.R_oeis_a069218_R2_H2_R1 (incr)

theorem OMA.solution : OMA.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro W V P inst h n
  have ht : W 0 + (∑ i ∈ range n, V i) ≤ ((range n).filter P).card + W n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, incr]
      have := (h n).2
      omega
  have := (h n).1
  omega
