import OMAStatements.S_mo_352333_c2

open CategoryTheory AlgebraicGeometry Opposite OMA.S_mo_352333_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_352333_c2.main := by
  intro D _ J S R X f p P
  let l (T : (CostructuredArrow J R)ᵒᵖ) (z : (points J (p ≫ f)).obj T) :
      T.unop ⟶ (CostructuredArrow.map f).obj (.mk (z.1 ≫ p)) :=
    CostructuredArrow.homMk (𝟙 _) (by simp [z.2])
  refine Function.bijective_iff_has_inverse.2 ⟨fun α => ⟨fun T => ↾fun z =>
    P.map (l T z).op (α.app (op (.mk (z.1 ≫ p))) ⟨z.1, rfl⟩), fun T U g => ?_⟩,
    fun β => ?_, fun α => ?_⟩
  · ext z
    let m : CostructuredArrow.mk ((J.map g.unop.left ≫ z.1) ≫ p) ⟶ .mk (z.1 ≫ p) :=
      CostructuredArrow.homMk g.unop.left (Category.assoc _ _ _).symm
    refine (congrArg (P.map _) (α.naturality_apply m.op ⟨z.1, rfl⟩)).trans ?_
    refine (P.map_comp_apply _ _ _).symm.trans ((congrArg (fun q => P.map q _) (Quiver.Hom.unop_inj ?_)).trans
      (P.map_comp_apply (l T z).op g _))
    ext
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · ext T z
    exact (β.naturality_apply (l T z).op _).symm.trans
      (congrArg (β.app T) (Subtype.ext (show J.map (𝟙 _) ≫ z.1 = z.1 by simp)))
  · ext ⟨⟨A, ⟨⟨⟩⟩, a⟩⟩ y
    obtain ⟨x : J.obj A ⟶ X, rfl : x ≫ p = a⟩ := y
    exact ConcreteCategory.congr_hom (P.map_id _) _
