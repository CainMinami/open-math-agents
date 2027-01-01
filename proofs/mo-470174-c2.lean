import OMAStatements.S_mo_470174_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_470174_c2.main := by
  intro C inst X Y f g θ F
  refine ⟨(θ.whiskerRight F.rightOp).toChainHomotopy, ?_⟩
  intro p
  change (SimplicialObject.Homotopy.ToChainHomotopy.hom
    (θ.whiskerRight F.rightOp) p (p + 1)).unop = _
  rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  simp only [unop_neg, unop_sum, unop_zsmul]
  rfl
