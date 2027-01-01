import OMAStatements.S_mo_512295

noncomputable section
open CategoryTheory Opposite OMA.S_mo_512295
namespace OMA.PointDescent

universe u

/-- A boundary lifting problem over the singleton has an actual solution.
Only one member of the cover and one point of its domain are used. -/
theorem actualLift {X Y : SP.{u}} (p : X ⟶ Y) (hp : LocalAcyclic p) :
    SSet.modelCategoryQuillen.I.rlp (atPt.map p) := by
  intro A B i hi
  constructor
  intro a b sq
  obtain ⟨m, U, q, cover, h⟩ := hp pt i hi a b sq.w
  obtain ⟨j, t, _⟩ := cover PUnit.unit
  let s : pt ⟶ U j := CompHausLike.ofHom _ ⟨fun _ => t, continuous_const⟩
  have ps : (q j).op ≫ s.op = 𝟙 _ := by
    rw [← op_comp, LightProfinite.isTerminalPUnit.hom_ext (s ≫ q j) (𝟙 _)]
    rfl
  obtain ⟨l, hl, hr⟩ := h j
  refine ⟨⟨⟨l ≫ X.map s.op, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, hl, Category.assoc, ← X.map_comp, ps, X.map_id, Category.comp_id]
  · change (l ≫ X.map s.op) ≫ p.app (op pt) = b
    rw [Category.assoc, p.naturality, ← Category.assoc, hr, Category.assoc,
      ← Y.map_comp, ps, Y.map_id, Category.comp_id]

variable {C P : Type*} [Category* C] [Category* P]

/-- Test descent against all tensors. Before restriction the right Kan extension
satisfies the hom adjunction on all presheaves, so this reduces to actualLift. -/
theorem descends {E : P ⥤ C} {R : C ⥤ P} (e : E ⊣ R)
    (K : C → SSet.{u} ⥤ C) (T : C → SP.{u} ⥤ P)
    (hK : ∀ (c : C) {X Y : SSet.{u}} (p : X ⟶ Y),
      SSet.modelCategoryQuillen.I.rlp p → IsIso ((K c).map p))
    (hT : ∀ c, Nonempty (T c ⋙ E ≅ atPt ⋙ K c)) (Z : C) :
    Hyper T (R.obj Z) := by
  intro X Y p hp c
  obtain ⟨d⟩ := hT c
  have : IsIso ((atPt ⋙ K c).map p) := hK c _ (actualLift p hp)
  have : IsIso (E.map ((T c).map p)) := by
    change IsIso ((T c ⋙ E).map p)
    rw [← NatIso.naturality_1 d.symm p]
    infer_instance
  constructor
  · intro f g h
    obtain ⟨a, rfl⟩ := (e.homEquiv _ _).surjective f
    obtain ⟨b, rfl⟩ := (e.homEquiv _ _).surjective g
    dsimp only at h
    rw [← e.homEquiv_naturality_left, ← e.homEquiv_naturality_left] at h
    rw [(cancel_epi _).mp ((e.homEquiv _ _).injective h)]
  · intro g
    obtain ⟨a, rfl⟩ := (e.homEquiv _ _).surjective g
    refine ⟨e.homEquiv _ _ (inv (E.map ((T c).map p)) ≫ a), ?_⟩
    dsimp only
    rw [← e.homEquiv_naturality_left, IsIso.hom_inv_id_assoc]

/-- Restrict the presheaf adjunction and transfer full faithfulness
across the resulting adjoint triple. -/
theorem unitIso {E : P ⥤ C} {R : C ⥤ P} (e : E ⊣ R) [IsIso e.counit]
    (H : ObjectProperty P) (h : ∀ x, H (R.obj x))
    {L : C ⥤ H.FullSubcategory} (adj : L ⊣ H.ι ⋙ E) : IsIso adj.unit := by
  let r := H.lift R h
  let e' : H.ι ⋙ E ⊣ r :=
    e.restrictFullyFaithful H.fullyFaithfulι
      (Functor.FullyFaithful.ofFullyFaithful (𝟭 C)) (Iso.refl _) (Iso.refl _)
  let t : Adjunction.Triple L (H.ι ⋙ E) r := ⟨adj, e'⟩
  apply t.isIso_unit_iff_isIso_counit.mpr
  change IsIso e'.counit
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  change IsIso ((𝟭 C).map (e'.counit.app X))
  dsimp only [e']
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  infer_instance

variable {D : Type*} [Category* D] {L : C ⥤ D} {U : D ⥤ C}

theorem freeTest (adj : L ⊣ U) (X : C) : PointOrthogonal U (L.obj X) := by
  intro A B f hf
  constructor
  · intro a b eq
    dsimp only at eq
    apply (adj.homEquiv X A).injective
    apply (cancel_mono (U.map f)).mp
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, eq]
  · intro b
    refine ⟨(adj.homEquiv X A).symm (adj.homEquiv X B b ≫ inv (U.map f)), ?_⟩
    apply (adj.homEquiv X B).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

/-- Testing the counit suffices for the reverse implication. -/
theorem image (adj : L ⊣ U) [IsIso adj.unit] (F : D) :
    L.essImage F ↔ PointOrthogonal U F := by
  constructor
  · rintro ⟨X, ⟨i⟩⟩ A B f hf
    obtain ⟨h₁, h₂⟩ := freeTest adj X f hf
    constructor
    · intro a b eq
      apply (cancel_epi i.hom).mp
      apply h₁
      simp only [Category.assoc, eq]
    · intro b
      obtain ⟨a, ha⟩ := h₂ (i.hom ≫ b)
      dsimp only at ha
      refine ⟨i.inv ≫ a, ?_⟩
      dsimp only
      rw [Category.assoc, ha, Iso.inv_hom_id_assoc]
  · intro h
    let f := adj.counit.app F
    have hf : IsIso (U.map f) := by
      have eq : U.map f = inv (adj.unit.app (U.obj F)) :=
        (cancel_epi _).mp ((adj.right_triangle_components F).trans
          (IsIso.hom_inv_id _).symm)
      rw [eq]
      infer_instance
    obtain ⟨s, hs⟩ := (h f hf).2 (𝟙 F)
    refine ⟨U.obj F, ⟨⟨f, s, ?_, hs⟩⟩⟩
    apply (freeTest adj (U.obj F) f hf).1
    dsimp only at hs ⊢
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

end OMA.PointDescent

theorem OMA.solution : type_of% @OMA.S_mo_512295.main := by
  intro C P _ _ E R e h K T hK hT L adj
  have hu := OMA.PointDescent.unitIso e (Hyper T)
    (OMA.PointDescent.descends e K T hK hT) adj
  exact ⟨hu, OMA.PointDescent.image adj⟩

end
