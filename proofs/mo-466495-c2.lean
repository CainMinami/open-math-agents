import OMAStatements.S_mo_466495_c2

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_466495_c2

namespace WeightedLimitComparison

universe u v

variable {C : Type u} [Category.{u} C] {D : Type v} [Category.{u} D]
  (W : C ⥤ Type u) (F : C ⥤ D)

/-- A compatible family of maps out of corepresentables acts on each element
of W by evaluating the corresponding map at the identity. -/
def descend (s : Cocone ((CategoryOfElements.π W).op ⋙ coyoneda)) : W ⟶ s.pt where
  app c := ↾fun w => coyonedaEquiv (s.ι.app (op (W.elementsMk c w)))
  naturality c d f := by
    ext w
    let g := CategoryOfElements.homMk (W.elementsMk c w)
      (W.elementsMk d (W.map f w)) f rfl
    change coyonedaEquiv (s.ι.app (op (W.elementsMk d (W.map f w)))) =
      s.pt.map f (coyonedaEquiv (s.ι.app (op (W.elementsMk c w))))
    erw [coyonedaEquiv_naturality]
    exact congrArg coyonedaEquiv (s.w g.op).symm

def density : IsColimit (weightCocone W) where
  desc := descend W
  fac s p := by
    apply coyonedaEquiv.injective
    erw [coyonedaEquiv_comp]
    change (descend W s).app _ (coyonedaEquiv (coyonedaEquiv.symm p.unop.snd)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  uniq s m h := by
    ext c w
    have hw := congrArg coyonedaEquiv (h (op (W.elementsMk c w)))
    erw [coyonedaEquiv_comp] at hw
    change m.app c (coyonedaEquiv (coyonedaEquiv.symm w)) = _ at hw
    rw [Equiv.apply_symm_apply] at hw
    exact hw

/-- Restrict along the density cocone, evaluated by co-Yoneda. -/
def restrictCone (X : D) (α : W ⟶ F ⋙ coyoneda.obj (op X)) :
    (Functor.const W.Elements).obj X ⟶ CategoryOfElements.π W ⋙ F :=
  Cone.π (WeightedCone.mk (W := W) (F := F) X (fun {c} w => α.app c w)
    (fun {_ _} w f => (α.naturality_apply f w).symm))

lemma restrictCone_app (X : D) (α : W ⟶ F ⋙ coyoneda.obj (op X)) (p : W.Elements) :
    (restrictCone W F X α).app p =
      coyonedaEquiv ((weightCocone W).ι.app (op p) ≫ α) := by
  erw [coyonedaEquiv_comp]
  change α.app p.fst p.snd = α.app p.fst (coyonedaEquiv (coyonedaEquiv.symm p.snd))
  rw [Equiv.apply_symm_apply]

/-- The legs of an ordinary cone classify a cocone into D(X,F(-)). -/
def classify (X : D) (β : (Functor.const W.Elements).obj X ⟶ CategoryOfElements.π W ⋙ F) :
    Cocone ((CategoryOfElements.π W).op ⋙ coyoneda) where
  pt := F ⋙ coyoneda.obj (op X)
  ι.app p := (coyonedaEquiv (F := F ⋙ coyoneda.obj (op X))).symm (β.app p.unop)
  ι.naturality p q f := by
    let H := F ⋙ coyoneda.obj (op X)
    have h : H.map f.unop.val (β.app q.unop) = β.app p.unop :=
      (Cone.mk X β).w f.unop
    change coyoneda.map f.unop.val.op ≫ (coyonedaEquiv (F := H)).symm (β.app q.unop) =
      (coyonedaEquiv (F := H)).symm (β.app p.unop) ≫ 𝟙 H
    erw [Category.comp_id, ← coyonedaEquiv_symm_map, h]
    rfl

def compareAt (h : IsColimit (weightCocone W)) (X : D) :
    (W ⟶ F ⋙ coyoneda.obj (op X)) ≃
      ((Functor.const W.Elements).obj X ⟶ CategoryOfElements.π W ⋙ F) where
  toFun := restrictCone W F X
  invFun β := h.desc (classify W F X β)
  left_inv α := by
    apply h.hom_ext
    intro p
    rw [h.fac]
    apply coyonedaEquiv.injective
    change coyonedaEquiv ((coyonedaEquiv (F := F ⋙ coyoneda.obj (op X))).symm
      ((restrictCone W F X α).app p.unop)) = _
    rw [Equiv.apply_symm_apply]
    exact restrictCone_app W F X α p.unop
  right_inv β := by
    apply NatTrans.ext
    funext p
    erw [restrictCone_app, h.fac]
    exact (coyonedaEquiv (F := F ⋙ coyoneda.obj (op X)) (X := p.fst)).apply_symm_apply (β.app p)

def comparison (h : IsColimit (weightCocone W)) :
    weightedCones W F ≅ (CategoryOfElements.π W ⋙ F).cones :=
  NatIso.ofComponents (fun X => (compareAt W F h X.unop).toIso) (by
    intro X Y f
    ext α
    apply NatTrans.ext
    funext p
    rfl)

/-- Transport the representing isomorphism, keeping track of the element
classified by the identity on the proposed limit object. -/
lemma represents_iff {J : Type u} [Category.{u} J] {G : J ⥤ D}
    {P : Dᵒᵖ ⥤ Type u} (e : P ≅ G.cones) (L : D) (α : P.obj (op L)) :
    (∃ r : yoneda.obj L ≅ P, r.hom.app (op L) (𝟙 L) = α) ↔
      Nonempty (IsLimit (Cone.mk L (e.hom.app (op L) α))) := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨IsLimit.ofRepresentableBy (Functor.representableByEquiv.symm (r ≪≫ e))⟩
  · rintro ⟨h⟩
    refine ⟨h.representableBy.toIso ≪≫ e.symm, ?_⟩
    have hid : h.homEquiv (𝟙 L) = e.hom.app (op L) α := by
      apply NatTrans.ext
      funext p
      exact Category.id_comp _
    change (e.app (op L)).inv (h.homEquiv (𝟙 L)) = α
    rw [hid]
    exact (e.app (op L)).hom_inv_id_apply α

end WeightedLimitComparison

open WeightedLimitComparison

theorem OMA.solution : type_of% @OMA.S_mo_466495_c2.main := by
  intro C _ D _ W F
  let h := density W
  exact ⟨⟨h⟩, comparison W F h, restrictCone_app W F, represents_iff (comparison W F h)⟩
