import OMAReductions.R_oeis_a215970_R1_H1_R1
import Mathlib

open Finset Filter Topology

theorem OMA.solution : OMA.R_oeis_a215970_R1_H1_R1.H2 := by
  intro f C hC hb
  let g := fun p : ℕ => if p.Prime then f p else 0
  have hg : Summable g := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
    apply Summable.of_norm_bounded h
    intro p
    rw [Real.norm_eq_abs, ← mul_div_assoc, mul_one]
    unfold g
    split
    · exact hb p (by assumption)
    · rw [abs_zero]
      positivity
  simp only [Nat.primesBelow_eq_filter_range, sum_filter]
  exact hg.hasSum.tendsto_sum_nat
