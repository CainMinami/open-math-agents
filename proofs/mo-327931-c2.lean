import OMAStatements.S_mo_327931_c2
open CategoryTheory Limits Opposite OMA.S_mo_327931_c2

private theorem enough (I : Type) [SmallCategory I] : EnoughProjectives (I ⥤ V) where
  presentation F := by
    let P := fun i : I => (evaluationLeftAdjoint V i).obj (F.obj i)
    have hp : ∀ i, Projective (P i) := fun i =>
      (evaluationAdjunctionRight V i).map_projective _ (by infer_instance)
    let f : ∐ P ⟶ F := Sigma.desc fun i => (evaluationAdjunctionRight V i).counit.app F
    refine ⟨{ p := ∐ P, f := f, epi := ?_ }⟩
    constructor
    intro G g h e
    apply NatTrans.ext
    funext i
    have a := congrArg (fun k => Sigma.ι P i ≫ k) e
    rw [← Category.assoc, ← Category.assoc, show Sigma.ι P i ≫ f =
      (evaluationAdjunctionRight V i).counit.app F from Sigma.ι_desc _ _] at a
    have b := congrArg ((evaluationAdjunctionRight V i).homEquiv (((evaluation I V).obj i).obj F) G) a
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
      ← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply, Category.id_comp,
      Category.id_comp] at b
    exact b

private theorem vanishes {I : Type} [SmallCategory I] [IsFiltered I]
    [HasProjectiveResolutions (I ⥤ V)] (X : I ⥤ V) :
    IsZero (((colim (J := I) (C := V)).leftDerived 1).obj X) := by
  let P := projectiveResolution X
  let L := colim (J := I) (C := V)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj L 1)
  change IsZero (((L.mapHomologicalComplex _).obj P.complex).homology 1)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact (P.complex_exactAt_succ 0).map L

theorem OMA.solution : type_of% @OMA.S_mo_327931_c2.main := by
  refine ⟨fun X => ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ X), ?_⟩
  intro J _ _
  have := enough Jᵒᵖ
  refine ⟨inferInstance, ?_⟩
  intro F
  have h : IsZero (limOne F) := (vanishes F.leftOp).op
  refine ⟨h, ?_⟩
  rintro ⟨e⟩
  have hs : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.mp (h.of_iso e.symm).unop
  exact zero_ne_one (hs.elim 0 1)
