import OMAReductions.R_oeis_a087705_R1_H2_R1_H1_R1
import Mathlib

/-! Telescope a block starting at any index. -/

theorem OMA.solution : OMA.R_oeis_a087705_R1_H2_R1_H1_R1.H2 := by
  intro z e he a r
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (∑ i ∈ Finset.range r, 3^i * 5^(r+1-1-i) * e (a+i)) =
        5 * ∑ i ∈ Finset.range r, 3^i * 5^(r-1-i) * e (a+i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [show r+1-1-i = (r-1-i)+1 by have := Finset.mem_range.mp hi; omega, pow_succ 5]
      ring
    rw [Finset.sum_range_succ, h, show a + (r+1) = (a+r)+1 by omega,
        show r+1-1-r = 0 by omega, pow_zero, pow_succ, mul_assoc, he, mul_add,
        mul_left_comm (3^r) 5, ih, pow_succ]
    ring
