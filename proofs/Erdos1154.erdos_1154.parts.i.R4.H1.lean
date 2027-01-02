-- Credit: @CainMinami
import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R4

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R4.H1 := by
  refine ⟨⟨⊥, Set.Countable.dimH_zero <| (Set.countable_range ((↑) : ℤ → ℝ)).mono ?_⟩,
    ⟨⊤, ?_⟩⟩
  · simpa using SetLike.coe_subset_coe.2 (bot_le : (⊥ : Subring ℝ) ≤ (Int.castRingHom ℝ).range)
  · rw [Subring.coe_top]
    exact Real.dimH_univ
