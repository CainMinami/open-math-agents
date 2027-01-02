import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a y ha
  unfold step
  split <;> rename_i h
  · have h1 : 2 * (-(y / 2)).natAbs = y.natAbs := by omega
    rw [mul_assoc, ← mul_assoc 2, mul_comm 2 a, mul_assoc, h1]
  · have h2 : (3 * y + 1).natAbs ≤ 3 * y.natAbs + 1 := by omega
    nlinarith [Nat.mul_le_mul_left (2 * a) h2]
