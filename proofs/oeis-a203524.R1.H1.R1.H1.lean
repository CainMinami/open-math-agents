import OMAReductions.R_oeis_a203524_R1_H1_R1

/-! Pair counting by the larger index for @thatoneguy006's formulation
of @para1lel's pair count. -/
open Finset

theorem OMA.solution : OMA.R_oeis_a203524_R1_H1_R1.H1 := by
  intro n R _
  dsimp only
  rw [filter_filter, card_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← card_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc, mem_Ico]
  have := (mem_Icc.mp hj).2
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.1.2.le.trans this⟩,h.1.2,h.2⟩⟩


