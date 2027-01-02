import OMAReductions.R_oeis_a067864_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a067864_R1_H2_R1_H2_R1.H1 := by
  intro N d hd hc
  let z := fun i => 2*(d i : ℤ)-9
  have hq : (N : ℤ) + 48*((univ.filter fun i => d i ≤ 1 ∨ 8 ≤ d i).card : ℤ) ≤
      ∑ i, z i ^ 2 := by
    calc
      _ = ∑ i, (1 + if d i ≤ 1 ∨ 8 ≤ d i then (48 : ℤ) else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hi := hd i
        dsimp [z]
        generalize d i = x at hi ⊢
        interval_cases x <;> norm_num
  dsimp only
  rw [OMA.R_oeis_a067864_R1_H2_R1.decompose, add_comm _ (17*(N : ℤ))]
  exact add_le_add (show 17*(N : ℤ) ≤ ∑ i, z i ^ 2 by omega) le_rfl
