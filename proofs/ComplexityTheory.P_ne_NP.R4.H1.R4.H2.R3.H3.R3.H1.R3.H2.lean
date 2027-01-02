import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3
-- Credit: @Zac0dev

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3.H2 := by
  intro fp h
  obtain ⟨M⟩ := h
  -- Relabel the output symbols so the same run computes the complemented list.
  let flip : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans flip
    outputsFun := ?_ }⟩
  intro p
  have cancel : (M.outputAlphabet.trans flip).invFun ∘ Bool.not = M.outputAlphabet.invFun := by
    funext b
    cases b <;> rfl
  simp only [id_eq, List.map_map, cancel]
  exact M.outputsFun p
