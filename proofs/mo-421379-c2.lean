import OMAStatements.S_mo_421379_c2

open MeasureTheory OMA.S_mo_421379_c2

theorem OMA.solution : type_of% @OMA.S_mo_421379_c2.main := by
  constructor
  · intro Ω inst μ
    dsimp only
    constructor
    · unfold ClosedTaxicab
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro A
        simp
      · intro A B C
        exact le_trans (measure_mono (by tauto_set)) (measure_union_le (A \ B) (B \ C))
      · intro A B X Y
        exact le_trans (measure_mono (by tauto_set)) (measure_union_le (A \ B) (X \ Y))
      · intro A B C
        simp [Set.inter_assoc]
      · intro A
        simp
      · intro b y z
        apply measure_mono
        tauto_set
      · intro a b c
        congr 1
        tauto_set
    · intro b
      constructor
      · rintro ⟨a, _, h⟩
        exact le_antisymm ((measure_mono (show bᶜ ⊆ Set.univ \ (a ∩ b) by tauto_set)).trans
          h.le) bot_le
      · intro h
        refine ⟨Set.univ, by simp, ?_⟩
        rw [show Set.univ \ (Set.univ ∩ b) = bᶜ by tauto_set]
        exact h
  · intro X d m e r h hs b
    obtain ⟨hr, _, _, _, _, _, adj⟩ := h
    have hc := (adj (r b e) b e).trans (hr _)
    exact ⟨hc, (hs _ _).trans hc⟩
