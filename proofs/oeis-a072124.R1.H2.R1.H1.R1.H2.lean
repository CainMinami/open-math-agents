import OMAReductions.R_oeis_a072124_R1_H2_R1_H1_R1
import Mathlib

/-! With one frequency at most N, balancing the other two minimizes the square sum. -/

theorem OMA.solution : OMA.R_oeis_a072124_R1_H2_R1_H1_R1.H2 := by
  intro x y z N hs hx
  zify at hs hx ⊢
  have ha : 0 ≤ (N:ℤ) - x := by omega
  have hb : 0 ≤ 2*((y:ℤ)+z) - x - 3*N := by omega
  nlinarith only [sq_nonneg ((y:ℤ)-z), mul_nonneg ha hb]
