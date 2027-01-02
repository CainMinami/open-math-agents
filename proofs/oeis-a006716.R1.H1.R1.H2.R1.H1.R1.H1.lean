import OMAReductions.R_oeis_a006716_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Integer square root recovers r from the high part of r^2 when b <= r.
-/

theorem OMA.solution : OMA.R_oeis_a006716_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro r b hb hr
  have bot := Nat.div_mul_le_self (r^2) b
  have top : r^2 < (r^2 / b + 1) * b :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    have := Nat.sub_le ((r^2 / b + 1) * b) 1
    nlinarith
  · rw [Nat.le_sqrt, ← sq]
    omega
