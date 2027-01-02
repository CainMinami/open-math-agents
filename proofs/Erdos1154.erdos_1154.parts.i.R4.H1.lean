import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R4

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R4.H1 := by
  refine ⟨⟨⊥, ?_⟩, ⟨⊤, ?_⟩⟩
  · rw [Subring.coe_bot]
    exact (Set.countable_range _).dimH_zero
  · rw [Subring.coe_top]
    exact Real.dimH_univ