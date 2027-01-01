import OMAStatements.S_mo_67389_c2

open CategoryTheory OMA.S_mo_67389_c2

theorem OMA.solution : type_of% @OMA.S_mo_67389_c2.main := by
  intro C D _ _ i h c
  obtain ⟨hf, hg, ha⟩ := h c
  let R := Over.post (X := c) i
  let L := R.leftAdjoint
  let a : L ⊣ R := Adjunction.ofIsRightAdjoint R
  let b : restrict L ⊣ restrict R := a.op.whiskerLeft (Type)
  have : IsIso b.unit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    rw [NatTrans.isIso_iff_isIso_app]
    intro Y
    change IsIso (X.map (a.counit.app Y.unop).op)
    infer_instance
  let ff := b.fullyFaithfulLOfIsIsoUnit
  refine ⟨L, ⟨a⟩, ⟨b⟩, ff.full, ff.faithful, ⟨?_⟩⟩
  exact ((Over.forget c).op.lanAdjunction (Type) |>.comp
    (i.op.lanAdjunction (Type))).leftAdjointUniq
      (b.comp ((Over.forget (i.obj c)).op.lanAdjunction (Type)))
