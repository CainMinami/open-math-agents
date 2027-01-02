import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1_H3_R1
import Mathlib

open Finset OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro α s f l
  have alt (m b : ℕ) :
      ∑ i ∈ range (b+1), (-1:ℤ)^i * ((m+1).choose i:ℤ) =
        (-1:ℤ)^b * (m.choose b:ℤ) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring
  have point (m : ℕ) : (∑ i ∈ range (2*l+2), (-1:ℤ)^i * (m.choose i:ℤ)) ≤
      if m=0 then 1 else 0 := by
    cases m with
    | zero =>
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (fun i _ hi => by
        rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
        simp)]
      simp
    | succ m =>
      rw [alt m (2*l+1),pow_succ,pow_mul]
      simp
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := s) (fun x _ => point (f x))).trans_eq (sum_boole (R := ℤ) _ _)
