import OMAReductions.R_oeis_a084617_R1_H2_R1
import Mathlib

open OMA.S_oeis_a084617 Finset

theorem OMA.solution : OMA.R_oeis_a084617_R1_H2_R1.H2 := by
  intro L r N x y mono hy sep k f w h
  have edge (j : ℕ) (hj : j < k) : w j ≤ y (f (j+1)) - y (f j) := by
    obtain ⟨lt,small⟩ := h j hj
    have wide := sep _ _ lt
    have pos := mono lt.le
    rcases small with zero|small
    · rw [zero]
      exact sub_nonneg.mpr pos
    by_contra! bad
    have t := mul_self_le_mul_self (sub_nonneg.mpr pos)
      (show y (f (j+1)) - y (f j) ≤ w j - 1 by omega)
    nlinarith only [t,small,wide]
  calc
    _ ≤ ∑ j ∈ range k, (y (f (j+1)) - y (f j)) :=
      sum_le_sum (fun j hj => edge j (mem_range.mp hj))
    _ = y (f k) - y (f 0) := sum_range_sub (fun j => y (f j)) k
    _ ≤ L := (sub_le_self _ (hy _).1).trans (hy _).2

