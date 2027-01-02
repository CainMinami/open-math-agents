import OMAReductions.R_Erdos234_erdos_234_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos234_erdos_234_R1_H2_R2.H3 := by
  intro x N a b d hab hd
  classical
  rw [← sub_div, div_pow]
  gcongr
  rw [← Finset.card_sdiff_add_card_eq_card (Finset.monotone_filter_right (Finset.range N)
    (p := (x · < a)) (q := (x · < b)) fun n _ h => lt_of_lt_of_le h hab)]
  push_cast
  rw [add_sub_cancel_right]
  norm_cast
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hp ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := hp
  exact ⟨⟨h1, h4⟩, abs_sub_le_iff.2 ⟨by linarith [h6 h4], by linarith [h3 h1]⟩⟩
