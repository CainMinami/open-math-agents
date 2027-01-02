import OMAReductions.R_mo_515132_R2_H2_R1
import Mathlib

/-!
# Step H1: the radius `n = 31`

Unfold both quantities ring by ring down to radius `0`, decide primality of the entries, and
compare: the axis prime sum at radius `31` does not divide the diagonal prime product.
-/

namespace OMA.P_mo_515132_R2_H2_R1_H1

open OMA.S_mo_515132

theorem axis_zero : axisPrimeSum 0 = 0 := by
  simp [axisPrimeSum]

theorem diagonal_zero : diagonalPrimeProduct 0 = 1 := by
  simp [diagonalPrimeProduct]

theorem axis_step (n : ℕ) (hn : 1 ≤ n) :
    axisPrimeSum n = ((axisEntries n).filter Nat.Prime).sum id + axisPrimeSum (n - 1) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  conv_lhs =>
    unfold axisPrimeSum
    rw [← Finset.insert_Icc_sub_one_right_eq_Icc hn, Finset.sum_insert hnot]
  rfl

theorem diagonal_step (n : ℕ) (hn : 1 ≤ n) :
    diagonalPrimeProduct n =
      ((diagonalEntries n).filter Nat.Prime).prod id * diagonalPrimeProduct (n - 1) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  conv_lhs =>
    unfold diagonalPrimeProduct
    rw [← Finset.insert_Icc_sub_one_right_eq_Icc hn, Finset.prod_insert hnot]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem radius31 : ¬ (axisPrimeSum 31 ∣ diagonalPrimeProduct 31) := by
  simp (disch := decide) only [axis_zero, diagonal_zero, axis_step, diagonal_step,
    Nat.reduceSub]
  norm_num [axisEntries, diagonalEntries, Finset.filter_insert, Finset.filter_singleton,
    Finset.sum_insert, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

end OMA.P_mo_515132_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_515132_R2_H2_R1.H1 := by
  unfold OMA.R_mo_515132_R2_H2_R1.H1
  intro n _ hn
  subst hn
  exact OMA.P_mo_515132_R2_H2_R1_H1.radius31
