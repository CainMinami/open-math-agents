import OMAReductions.R_oeis_a275492_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a275492_R1_H1_R1.H3 := by
  intro N f low
  let I := Ico N (2*N)
  let B := I.filter fun j => ¬ 0 < f j
  have h : (B.card:ℝ) ≤ ∑ j ∈ I, (f j-1)^2 := by
    calc
      _ = ∑ _j ∈ B, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ B, (f j-1)^2 := by
        refine sum_le_sum fun j h => ?_
        have hj := le_of_not_gt (mem_filter.mp h).2
        nlinarith [sq_nonneg (f j)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hb : 2*B.card < N := by
    have hh : 2*(B.card:ℝ) < N := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_lt low
    exact_mod_cast hh
  have total := card_filter_add_card_filter_not (s := I) (fun j => 0 < f j)
  change (I.filter fun j => 0 < f j).card + B.card = I.card at total
  rw [show I.card = N by rw [Nat.card_Ico]; omega] at total
  change N < 2*(I.filter fun j => 0 < f j).card
  omega
