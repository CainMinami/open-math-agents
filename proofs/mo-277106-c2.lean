import OMAStatements.S_mo_277106_c2

open Matrix OMA.S_mo_277106_c2

theorem OMA.solution : type_of% @OMA.S_mo_277106_c2.main := by
  intro S inst a b c d a' b' c' d'
  refine ⟨assemble (M a b c d) (M a' b' c' d'), rfl, ?_⟩
  simp only [assemble, M, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, det_fromBlocks_one₂₂,
    Matrix.neg_mul, Matrix.one_mul, sub_neg_eq_add, det_fin_two, splice,
    Matrix.add_apply]
  constructor <;> simp <;> ring
