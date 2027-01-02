import OMAReductions.R_oeis_a047704_R1_H2_R1_H1_R1
import Mathlib

/-! Recover two positive pairs from the quadratic equation by the sum of cubes identity. -/

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R1_H1_R1.H3 := by
  intro N p q a b ha hb he
  have hpa : 2*a < 2*p+1 := by omega
  have hqb : 2*b < 2*q+1 := by omega
  refine ⟨![2*p+1+2*a,2*p+1-2*a,2*q+1+2*b,2*q+1-2*b], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]
    zify [hpa.le, hqb.le] at he ⊢
    linear_combination 2 * he
