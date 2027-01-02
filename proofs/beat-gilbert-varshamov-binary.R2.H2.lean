import OMAReductions.R_beat_gilbert_varshamov_binary_R2
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_beat_gilbert_varshamov_binary_R2.H2 := by
  classical
  intro n d U L _ hL h
  refine ⟨U.filter fun x => (U.filter fun y => hammingDist x y < d).card ≤ 2 * L, filter_subset _ _, ?_,
    fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (mem_filter.1 hx).2⟩
  have a := card_filter_add_card_filter_not (s := U) (fun x => (U.filter fun y => hammingDist x y < d).card ≤ 2 * L)
  have b := card_nsmul_le_sum (U.filter fun x => ¬ (U.filter fun y => hammingDist x y < d).card ≤ 2 * L)
    (fun x => (U.filter fun y => hammingDist x y < d).card) (2 * L) fun x hx => (not_le.1 (mem_filter.1 hx).2).le
  have c := (b.trans (sum_le_sum_of_subset (filter_subset _ _))).trans h
  rw [smul_eq_mul, ← mul_assoc] at c
  have := Nat.le_of_mul_le_mul_right c hL
  omega
