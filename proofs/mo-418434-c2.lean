import OMAStatements.S_mo_418434_c2
open CategoryTheory OMA.S_mo_418434_c2
open scoped CategoryTheory.Prod
private theorem squareExt {A B : Type} [Category.{0} A] [Category.{0} B]
    {F : A × B ⥤ B} {a b : Total F} {f g : AlgSquare a b}
    (hu : f.u = g.u) (hv : f.v = g.v) : f = g := by
  cases f
  cases g
  simp only at hu hv
  subst_vars
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_418434_c2.main := by
  intro A B ca cb
  constructor
  · intro F
    apply Functor.IsFibered.of_exists_isStronglyCartesian
    intro a r f
    let b : Total F := ⟨r, a.x, F.map (f ×ₘ 𝟙 a.x) ≫ a.act⟩
    let t : b ⟶ a := ⟨f, 𝟙 a.x, (Category.comp_id b.act).symm⟩
    refine ⟨b, t, { toIsHomLift := Functor.IsHomLift.map (p := projection F) t, universal_property' := ?_ }⟩
    intro d g h lift
    have E : g ≫ f = h.u := CategoryTheory.IsHomLift.eq_of_isHomLift (projection F) (g ≫ f) h
    let k : d ⟶ b := ⟨g, h.v, by
      change F.map (g ×ₘ h.v) ≫ F.map (f ×ₘ 𝟙 a.x) ≫ a.act = _
      erw [← Category.assoc, ← F.map_comp]
      change F.map ((g ≫ f) ×ₘ (h.v ≫ 𝟙 a.x)) ≫ a.act = _
      erw [E, Category.comp_id]
      exact h.comm⟩
    refine ⟨k, ⟨Functor.IsHomLift.map (p := projection F) k, squareExt E (Category.comp_id _)⟩, ?_⟩
    rintro l ⟨hl, el⟩
    apply squareExt
    · exact (@CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ (projection F) d b g l hl).symm
    · exact (Category.comp_id l.v).symm.trans (congrArg AlgSquare.v el)
  · intro G
    let F := CategoryTheory.Prod.fst A B ⋙ G
    let P : Total F ⥤ Comma G (𝟭 B) :=
      { obj := fun a => ⟨a.c, a.x, a.act⟩
        map := fun h => ⟨h.u, h.v, h.comm⟩
        map_id := by intros; rfl
        map_comp := by intros; rfl }
    let Q : Comma G (𝟭 B) ⥤ Total F :=
      { obj := fun a => ⟨a.left, a.right, a.hom⟩
        map := fun h => ⟨h.left, h.right, h.w⟩
        map_id := by intros; rfl
        map_comp := by intros; rfl }
    exact ⟨⟨P, Q, Iso.refl _, Iso.refl _, by intro a; exact Category.id_comp _⟩, rfl⟩
