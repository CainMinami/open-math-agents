import OMAReductions.R_oeis_a087790_R2_H1_R1
import Mathlib

/-! Control an arbitrary prefix by bracketing it with consecutive block endpoints. -/

open OMA.S_oeis_a087790 Finset

theorem OMA.solution : OMA.R_oeis_a087790_R2_H1_R1.H2 := by
  intro f m N D A hm hseg hgrid
  let q := N/m
  have h₀ : m*q ≤ N := Nat.mul_div_le N m
  have h₁ : N ≤ m*q+m := by
    have e : N%m + m*q = N := Nat.mod_add_div N m
    have := Nat.mod_lt N hm
    omega
  have eq : m*(q+1) = m*q+m := by ring
  have lo := (abs_le.mp (hgrid q (by omega) h₁)).1
  have up := (abs_le.mp (hgrid (q+1) (by omega) (by omega))).2
  have hl := hseg (m*q) (N-m*q) (by omega)
  have hu := hseg N (m*(q+1)-N) (by omega)
  have e₀ : (∑ i ∈ range (m*q), f i) + (∑ i ∈ range (N-m*q), f (m*q+i)) =
      ∑ i ∈ range N, f i := by rw [← sum_range_add, Nat.add_sub_of_le h₀]
  have e₁ : (∑ i ∈ range N, f i) + (∑ i ∈ range (m*(q+1)-N), f (N+i)) =
      ∑ i ∈ range (m*(q+1)), f i := by
    rw [← sum_range_add, Nat.add_sub_of_le (by omega : N ≤ m*(q+1))]
  rw [abs_le]
  constructor <;> omega
