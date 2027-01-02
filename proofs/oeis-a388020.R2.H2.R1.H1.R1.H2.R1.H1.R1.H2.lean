import OMAReductions.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro q k u v hk hu hv
  let D := ∑ i ∈ range k, q^i
  have hd : 0 < D := by
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hk, by simp⟩
  have he : 2*u = D + v := by
    rw [hu, sum_range_succ, hv]
  have hp : 2*u = D*q + 1 := by
    rw [hu, sum_range_succ', pow_zero]
    unfold D
    simp only [pow_succ, sum_mul]
  have diff : 2*u - v = D := by omega
  have num : 2*u - 1 = D*q := by omega
  rw [diff, num]
  exact ⟨by omega, dvd_mul_right _ _, Nat.mul_div_cancel_left q hd⟩
