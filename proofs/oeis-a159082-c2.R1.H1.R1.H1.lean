import OMAReductions.R_oeis_a159082_c2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a159082_c2_R1_H1_R1.H1 := by
  intro z w R A h
  let f (p : ℕ) := R p * ∏ q ∈ Ico p z, w q
  have he (p : ℕ) (hp : p ∈ range z) :
      (A p - (1-w p)*R p) * (∏ q ∈ Ico (p+1) z, w q) = f p - f (p+1) := by
    dsimp only [f]
    rw [Finset.prod_eq_prod_Ico_succ_bot (mem_range.mp hp) w]
    have ha : A p = R p - R (p+1) := by linarith only [h p]
    rw [ha]
    ring
  rw [sum_congr rfl he, sum_range_sub']
  simp [f]
