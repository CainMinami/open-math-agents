import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro a u n ha
  let count := fun m : ℕ => ∑ i ∈ Finset.range m, (u i % 2).toNat
  have key (m : ℕ) :
      (∏ i ∈ Finset.range m, if u i % 2 = 0 then a else 6*a+2) * a^(count m) =
        a^m * (6*a+2)^(count m) := by
    induction m with
    | zero => simp [count]
    | succ m ih =>
      have hc : count (m+1) = count m + (u m % 2).toNat := Finset.sum_range_succ _ _
      rw [Finset.prod_range_succ, hc, pow_succ a m]
      by_cases h : u m % 2 = 0
      · rw [if_pos h, h, Int.toNat_zero, add_zero]
        convert congrArg (fun z : ℕ => z * a) ih using 1 <;> ring
      · have h1 : (u m % 2).toNat = 1 := by omega
        rw [if_neg h, h1, pow_succ a (count m), pow_succ (6*a+2) (count m)]
        convert congrArg (fun z : ℕ => z * (a * (6*a+2))) ih using 1 <;> ring
  change (6*a+2)^(count n) < 2^n * a^(count n) → _
  intro h
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (a^(count n)))
  rw [key]
  exact (Nat.mul_lt_mul_of_pos_left h (pow_pos ha n)).trans_eq (by rw [mul_pow]; ring)
