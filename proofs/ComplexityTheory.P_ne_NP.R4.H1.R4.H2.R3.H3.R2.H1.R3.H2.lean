import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R3
-- Credit: @Zac0dev

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R3.H2 := by
  intro fp h
  obtain ⟨M⟩ := h
  -- Interpret each output symbol as the opposite bit, leaving the run unchanged.
  let flipBit : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have encode (bits : List Bool) :
      (bits.map (!·)).map (M.outputAlphabet.trans flipBit).invFun =
        bits.map M.outputAlphabet.invFun := by
    rw [List.map_map]
    congr 1
    funext b
    cases b <;> rfl
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet.trans flipBit
            time := M.time
            outputsFun := ?_ }⟩
  intro p
  rw [id_eq, encode]
  exact M.outputsFun p
