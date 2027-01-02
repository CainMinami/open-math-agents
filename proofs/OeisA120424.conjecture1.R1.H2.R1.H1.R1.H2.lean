import OMAReductions.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1
import Mathlib

open OeisA120424 Finset Filter OMA.R_OeisA120424_conjecture1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1.H2 := by
  intro E hpos m t
  let S := (range m).filter (fun j => 2^(t+1) ∣ E j)
  have bound (j) (hj : j ∈ S) : (t+1)*(t+2) ≤ 2*padicValNat 2 (E j)^2 := by
    have h := (padicValNat_dvd_iff_le (hpos j).ne').mp (mem_filter.mp hj).2
    nlinarith only [Nat.pow_le_pow_left h 2,Nat.zero_le t,Nat.zero_le (t^2)]
  have h := sum_le_sum bound
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  have hs : (∑ j ∈ S, padicValNat 2 (E j)^2) ≤ ∑ j ∈ range m, padicValNat 2 (E j)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  exact h.trans (Nat.mul_le_mul_left _ hs)
