import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f w D x hs n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.prod_range_succ, pow_succ]
    calc
      _ = D^n * (D * (f (f^[n] x)).natAbs) := by ring
      _ ≤ D^n * (w (f^[n] x) * (f^[n] x).natAbs) := Nat.mul_le_mul_left _ (hs n)
      _ = (D^n * (f^[n] x).natAbs) * w (f^[n] x) := by ring
      _ ≤ _ := by
        exact (Nat.mul_le_mul_right (w (f^[n] x)) ih).trans_eq (by ring)
