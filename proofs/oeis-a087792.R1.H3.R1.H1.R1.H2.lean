import OMAReductions.R_oeis_a087792_R1_H3_R1_H1_R1
import Mathlib

/-! Telescope an arbitrary integer remainder recurrence. -/

open OMA.S_oeis_a087792 Finset

theorem OMA.solution : OMA.R_oeis_a087792_R1_H3_R1_H1_R1.H2 := by
  intro y d h N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hs : (∑ k ∈ range n, 3^k * 4^(n+1-1-k) * d k) =
        4 * ∑ k ∈ range n, 3^k * 4^(n-1-k) * d k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn := mem_range.mp hk
      rw [show n+1-1-k = n-1-k+1 by omega, pow_succ]
      ring
    rw [hs, show n+1-1-n = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]
    linear_combination 4 * ih + (3:ℤ)^n * h n
