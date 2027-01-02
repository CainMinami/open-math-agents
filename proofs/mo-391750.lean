import OMAStatements.S_mo_391750
noncomputable section
open CategoryTheory CategoryTheory.Bicategory OMA.S_mo_391750
namespace OMA.GrayCleavage
universe u v w u' v' w' u'' v'' w''
variable {E : Type u} {D : Type u'} {B : Type u''}
  [Bicategory.{w,v} E] [Bicategory.{w',v'} D] [Bicategory.{w'',v''} B]
  [Strict E] [Strict D] {J : E ⥤ᵖ D} {q : D ⥤ᵖ B}
  (L : Ordinary J q) {x y z : D}

/- The only possible lift of a two-cell is obtained by conjugating a
whiskered cell by the chosen invertible comparisons and factoring. -/
def cell {f g : x ⟶ y} (a : f ⟶ g) : L.r.map f ⟶ L.r.map g :=
  Classical.choose ((L.compare y (L.r.obj x) (L.r.map f) (L.r.map g)).2
    ((L.sq f).hom ≫ L.k x ◁ a ≫ (L.sq g).inv))

lemma commute {f g : x ⟶ y} (a : f ⟶ g) :
    J.map₂ (cell L a) ▷ L.k y ≫ (L.sq g).hom = (L.sq f).hom ≫ L.k x ◁ a := by
  have h : J.map₂ (cell L a) ▷ L.k y = (L.sq f).hom ≫ L.k x ◁ a ≫ (L.sq g).inv :=
    Classical.choose_spec ((L.compare y (L.r.obj x) (L.r.map f) (L.r.map g)).2
      ((L.sq f).hom ≫ L.k x ◁ a ≫ (L.sq g).inv))
  rw [h]
  simp

lemma unique {f g : x ⟶ y} (a : f ⟶ g) (b : L.r.map f ⟶ L.r.map g)
    (hb : J.map₂ b ▷ L.k y ≫ (L.sq g).hom = (L.sq f).hom ≫ L.k x ◁ a) :
    cell L a = b := by
  apply (L.compare y (L.r.obj x) (L.r.map f) (L.r.map g)).1
  apply (cancel_mono (L.sq g).hom).1
  exact (commute L a).trans hb.symm

lemma identity (f : x ⟶ y) : cell L (𝟙 f) = 𝟙 (L.r.map f) := by
  apply unique
  simp

lemma vertical {f g h : x ⟶ y} (a : f ⟶ g) (b : g ⟶ h) :
    cell L (a ≫ b) = cell L a ≫ cell L b := by
  apply unique
  rw [PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, commute, ← Category.assoc,
    commute, Category.assoc, whiskerLeft_comp]

/- Only identities needed a lift. For arbitrary h, paste the factorization
of the corresponding identity with the ordinary lift of h. -/
lemma cartesian (d : D) : Cartesian J q (L.k d) := by
  refine ⟨L.baseEquiv d, ?_, L.compare d⟩
  intro a h
  obtain ⟨u, ⟨i⟩⟩ := L.seed a
  refine ⟨u ≫ L.r.map h, ⟨?_⟩⟩
  exact whiskerRightIso (J.mapComp u (L.r.map h)) (L.k d) ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso (J.map u) (L.sq h) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso i h ≪≫ λ_ h

/- Transport across the functor equations of r. The comparison J need
not be strict, so its compositor stays in these calculations. -/
lemma mapLeft (f : x ⟶ y) {g g' : y ⟶ z} (b : L.r.map g ⟶ L.r.map g') :
    J.map₂ (eqToHom (L.r.map_comp f g) ≫
       L.r.map f ◁ b ≫ eqToHom (L.r.map_comp f g').symm) ≫ compositor J L.r f g' =
    compositor J L.r f g ≫ J.map (L.r.map f) ◁ J.map₂ b := by
  simp [compositor, Pseudofunctor.map₂_whisker_left, PrelaxFunctor.map₂_eqToHom]

lemma mapRight {f f' : x ⟶ y} (b : L.r.map f ⟶ L.r.map f') (g : y ⟶ z) :
    J.map₂ (eqToHom (L.r.map_comp f g) ≫
       b ▷ L.r.map g ≫ eqToHom (L.r.map_comp f' g).symm) ≫ compositor J L.r f' g =
    compositor J L.r f g ≫ J.map₂ b ▷ J.map (L.r.map g) := by
  simp [compositor, Pseudofunctor.map₂_whisker_right, PrelaxFunctor.map₂_eqToHom]

/- Push a 2-cell across the pasting of two squares. The two versions
use interchange in opposite directions. -/
lemma left (f : x ⟶ y) {g g' : y ⟶ z} (a : g ⟶ g') :
    cell L (f ◁ a) = eqToHom (L.r.map_comp f g) ≫
      L.r.map f ◁ cell L a ≫ eqToHom (L.r.map_comp f g').symm := by
  apply unique
  rw [L.paste, L.paste, ← Category.assoc (J.map₂ _ ▷ L.k z), ← comp_whiskerRight, mapLeft,
    comp_whiskerRight]
  simp only [Category.assoc]
  have h := congrArg (fun b => J.map (L.r.map f) ◁ b) (commute L a)
  simp only [whiskerLeft_comp] at h
  rw [associator_naturality_middle_assoc, ← Category.assoc
    (J.map (L.r.map f) ◁ J.map₂ (cell L a) ▷ L.k z), h,
    Category.assoc (J.map (L.r.map f) ◁ (L.sq g).hom),
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

lemma right {f f' : x ⟶ y} (a : f ⟶ f') (g : y ⟶ z) :
    cell L (a ▷ g) = eqToHom (L.r.map_comp f g) ≫
      cell L a ▷ L.r.map g ≫ eqToHom (L.r.map_comp f' g).symm := by
  apply unique
  rw [L.paste, L.paste, ← Category.assoc (J.map₂ _ ▷ L.k z), ← comp_whiskerRight, mapRight,
    comp_whiskerRight]
  simp only [Category.assoc]
  have h := congrArg (fun b => b ▷ g) (commute L a)
  simp only [comp_whiskerRight] at h
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,
    ← Category.assoc (J.map₂ (cell L a) ▷ L.k y ▷ g), h, Category.assoc ((L.sq f).hom ▷ g),
    associator_naturality_middle]

def extend : StrictPseudofunctor D E :=
  StrictPseudofunctor.mk'' {
    obj := L.r.obj
    map := L.r.map
    map_id := L.r.map_id
    map_comp := L.r.map_comp
    map₂ := cell L
    map₂_id := identity L
    map₂_comp := vertical L
    map₂_whisker_left := fun f _ _ a => left L f a
    map₂_whisker_right := fun a g => right L a g
  }

def universal : Pseudofunctor.StrongTrans ((extend L).toPseudofunctor.comp J)
    (Pseudofunctor.id D) where
  app := L.k
  naturality := L.sq
  naturality_naturality := commute L
  naturality_id d := by
    erw [Pseudofunctor.id_mapId, Iso.refl_hom, whiskerLeft_id, Category.comp_id (L.sq (𝟙 d)).hom]
    exact L.one d
  naturality_comp f g := by
    erw [Pseudofunctor.id_mapComp, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
    exact L.paste f g

def forget (R : StrictPseudofunctor D E)
    (c : Pseudofunctor.StrongTrans (R.toPseudofunctor.comp J) (Pseudofunctor.id D))
    (u : ∀ d, Cartesian J q (r := R.obj d) (c.app d)) : Ordinary J q where
  r := R.toFunctor
  k := c.app
  baseEquiv := fun d => (u d).1
  seed := fun x => (u (J.obj x)).2.1 x (𝟙 (J.obj x))
  compare := fun d => (u d).2.2
  sq := c.naturality
  one d := by
    have h := c.naturality_id d
    erw [Pseudofunctor.id_mapId, Iso.refl_hom, whiskerLeft_id, Category.comp_id (c.naturality (𝟙 d)).hom,
      Pseudofunctor.comp_mapId, R.mapId_eq_eqToIso] at h
    exact h
  paste f g := by
    have h := c.naturality_comp f g
    erw [Pseudofunctor.id_mapComp, Iso.refl_hom, whiskerLeft_id, Category.comp_id,
      Pseudofunctor.comp_mapComp, R.mapComp_eq_eqToIso] at h
    exact h

end OMA.GrayCleavage
open OMA.GrayCleavage

theorem OMA.solution : type_of% @OMA.S_mo_391750.main := by
  intro E D B _ _ _ _ _ J q
  constructor
  · rintro ⟨R, c, hc⟩
    exact ⟨OMA.GrayCleavage.forget R c hc⟩
  · rintro ⟨L⟩
    exact ⟨OMA.GrayCleavage.extend L, OMA.GrayCleavage.universal L, OMA.GrayCleavage.cartesian L⟩

end
