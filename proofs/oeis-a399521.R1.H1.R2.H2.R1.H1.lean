import OMAReductions.R_oeis_a399521_R1_H1_R2_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a399521_R1_H1_R2_H2_R1.H1 := by
  intro f B d N h x hx m c
  induction m with
  | zero => simp
  | succ m ih =>
    have shift (j : ℕ) : f (x + B * (d+j)) = f (x + B*j) := by
      rw [mul_add,add_comm (B*d),←add_assoc]
      exact h _ (by omega)
    rw [Nat.mul_succ,add_comm (d*m),sum_range_add,Nat.succ_mul]
    have htail : (∑ j ∈ range (d*m), if f (x+B*(d+j)) = c then 1 else 0) =
        (∑ j ∈ range (d*m), if f (x+B*j) = c then 1 else 0) := by
      apply sum_congr rfl
      intro j _
      rw [shift]
    rw [htail, ih, add_comm]
