import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2
import Mathlib

/-! A weighted sum can lose at most twice the size of the forbidden set times the weight bound. -/

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2.H2 := by
  intro e S B w L hL hS hw hsum
  by_contra! hfail
  let U := B ∪ B.image (fun n => e - n)
  have hcard : (S ∩ U).card ≤ 2 * B.card := by
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le)
  apply (not_le_of_gt hsum)
  calc
    ∑ n ∈ S, w n ≤ ∑ n ∈ S, if n ∈ U then L else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      split_ifs with h
      · exact hw n hn
      · apply hfail n hn
        · exact fun hB => h (Finset.mem_union_left _ hB)
        · intro hB
          apply h
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨e - n, hB, Nat.sub_sub_self (hS n hn)⟩)
    _ = ((S ∩ U).card : ℝ) * L := by
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
