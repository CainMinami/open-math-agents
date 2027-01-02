import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro x hx f i
  induction i with
  | zero => exact ⟨iff_of_true hx rfl, ne_of_lt hx⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (-((if f^[i] x%2=0 then f^[i] x else 3*(f^[i] x)+1)/2) < 0 ↔ _) ∧ _
    unfold f at *
    split <;> omega
